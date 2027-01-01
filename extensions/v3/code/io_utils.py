"""Shared strict JSON readers and non-destructive output preflight.

The distributed inputs are read-only to the command-line programs.  Rebuilds
belong in a separate directory such as .check; publishing the new files is a
separate packaging operation.  These checks prevent accidental path overlap,
including existing symlink and hard-link aliases.  They do not claim protection
against another process changing the filesystem after the preflight.
"""
from __future__ import annotations

import gzip
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROTECTED_DIRECTORIES = (
    "code", "certificates", "source_input", "proofs", "assets", "results",
    "review_input", "provenance",
)


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def _nonfinite(value):
    raise ValueError(f"non-finite JSON number: {value}")


def _finite_float(value):
    result = float(value)
    if not math.isfinite(result):
        _nonfinite(value)
    return result


def strict_json_loads(raw):
    """Reject duplicate keys at every depth and non-finite numeric values."""
    return json.loads(raw, object_pairs_hook=_unique_object,
                      parse_constant=_nonfinite, parse_float=_finite_float)


def load_json(path):
    path = Path(path)
    raw = path.read_bytes()
    if path.suffix == ".gz":
        raw = gzip.decompress(raw)
    return strict_json_loads(raw)


def _resolve(path):
    try:
        return Path(path).resolve()
    except (OSError, RuntimeError) as exc:
        raise ValueError(f"cannot resolve output/input path: {path}") from exc


def _within(path, parent):
    return path == parent or parent in path.parents


def _protected_paths(inputs):
    protected = {ROOT / name for name in PROTECTED_DIRECTORIES}
    protected.add(ROOT / "MANIFEST.sha256")
    protected.update(ROOT.glob("*.md"))
    protected.update(ROOT.glob("*PROVENANCE*.json"))
    manifest = ROOT / "MANIFEST.sha256"
    if manifest.is_file():
        for line in manifest.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            fields = line.split(maxsplit=1)
            if len(fields) != 2:
                raise ValueError("malformed input manifest")
            name = Path(fields[1].lstrip("*"))
            if name.is_absolute() or ".." in name.parts:
                raise ValueError("unsafe input manifest path")
            protected.add(ROOT / name)
    protected.update(Path(p) for p in inputs if p is not None)
    return {_resolve(p) for p in protected}


def _input_inodes(protected):
    inodes = set()
    for path in protected:
        paths = path.rglob("*") if path.is_dir() else (path,)
        for item in paths:
            if item.is_file():
                stat = item.stat()
                inodes.add((stat.st_dev, stat.st_ino))
    return inodes


def guard_output_file(path, inputs=()):
    """Validate a file destination before calculation or filesystem mutation."""
    output = _resolve(path)
    if output.is_dir():
        raise ValueError(f"output file is a directory: {path}")
    protected = _protected_paths(inputs)
    for source in protected:
        if _within(output, source) or _within(source, output):
            raise ValueError(f"output overlaps protected input: {path}")
    if output.exists():
        if not output.is_file():
            raise ValueError(f"output is not a regular file: {path}")
        stat = output.stat()
        if (stat.st_dev, stat.st_ino) in _input_inodes(protected):
            raise ValueError(f"output aliases protected input: {path}")
    return output


def guard_output_directory(path, inputs=()):
    """Reject overlapping trees and existing aliases before writing outputs."""
    output = _resolve(path)
    if output.exists() and not output.is_dir():
        raise ValueError(f"output directory is not a directory: {path}")
    protected = _protected_paths(inputs)
    for source in protected:
        if _within(output, source) or _within(source, output):
            raise ValueError(f"output overlaps protected input: {path}")
    if output.exists():
        inodes = _input_inodes(protected)
        for item in output.rglob("*"):
            if item.is_symlink():
                raise ValueError(f"existing output tree contains a symlink: {item}")
            if item.is_file():
                stat = item.stat()
                if (stat.st_dev, stat.st_ino) in inodes:
                    raise ValueError(f"output tree aliases protected input: {item}")
    return output
