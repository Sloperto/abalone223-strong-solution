"""Verify every recorded SHA-256 input without modifying the package."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from io_utils import ROOT, guard_output_file


def manifest_entries(root):
    root = Path(root).resolve()
    manifest = root / "MANIFEST.sha256"
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        fields = line.split(maxsplit=1)
        if len(fields) != 2:
            raise ValueError("malformed manifest line")
        digest, name = fields
        name = name.lstrip("*")
        path = Path(name)
        if (path.is_absolute() or ".." in path.parts or name in entries or
                name == "MANIFEST.sha256" or len(digest) != 64 or
                any(c not in "0123456789abcdef" for c in digest)):
            raise ValueError("invalid or duplicate manifest entry: " + name)
        entries[name] = digest
    if not entries:
        raise ValueError("empty manifest")
    return entries


def verify_manifest(root=ROOT):
    root = Path(root).resolve()
    manifest = root / "MANIFEST.sha256"
    entries = manifest_entries(root)
    for name, digest in entries.items():
        actual = root / name
        if not actual.is_file() or actual.is_symlink() or root not in actual.resolve().parents:
            raise ValueError("unsafe or missing manifest file: " + name)
        observed = hashlib.sha256(actual.read_bytes()).hexdigest()
        if digest != observed:
            raise ValueError("manifest hash mismatch: " + name)
    return {"status": "PASS", "recorded_files_verified": len(entries),
            "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
            "meaning": "Every listed input hash matched at the start of this run; this is not an authorship signature."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    inputs = [args.root / "MANIFEST.sha256", *(args.root / name for name in manifest_entries(args.root))]
    output = guard_output_file(args.output, inputs=inputs) if args.output else None
    report = verify_manifest(args.root)
    content = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if output:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(content)
    print(content, end="")


if __name__ == "__main__":
    main()
