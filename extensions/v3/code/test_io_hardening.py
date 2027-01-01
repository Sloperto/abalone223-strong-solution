"""Regression checks for the reported JSON ambiguity and output collisions.

Cases test actual checker/CLI entry points as well as the shared preflight.
All temporary fixtures are outside distributed inputs; no assertion statements
are used, so the same checks run under Python -O and -OO.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from io_utils import (ROOT, guard_output_directory, guard_output_file,
                      load_json, strict_json_loads)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(work_parent):
    cases = []

    def reject(label, operation, expected):
        try:
            operation()
        except (ValueError, OSError) as exc:
            require(expected in str(exc), f"{label}: unexpected rejection: {exc}")
            cases.append({"case": label, "result": "REJECTED"})
        else:
            raise ValueError("accepted unsafe/ambiguous input: " + label)

    source_files = [p for p in ROOT.rglob("*") if p.is_file() and
                    not any(part.startswith(".") or part == "__pycache__"
                            for part in p.relative_to(ROOT).parts) and
                    p.suffix != ".pyc"]
    before = {p: hashlib.sha256(p.read_bytes()).hexdigest() for p in source_files}
    require(strict_json_loads('{"a": 1, "child": {"a": 2}, "x": 0.5}') ==
            {"a": 1, "child": {"a": 2}, "x": 0.5}, "valid strict JSON rejected")
    for label, raw in (
        ("top-level duplicate JSON key", '{"x":0,"x":1}'),
        ("nested duplicate JSON key", '{"outer":[{"bound":1,"bound":3}]}'),
        ("NaN JSON value", '{"x":NaN}'),
        ("Infinity JSON value", '{"x":Infinity}'),
        ("overflowed JSON float", '{"x":1e999}'),
    ):
        reject(label, lambda raw=raw: strict_json_loads(raw),
               "duplicate JSON key" if "duplicate" in label else "non-finite JSON number")

    with tempfile.TemporaryDirectory(prefix="io-regression-", dir=work_parent) as tmp:
        tmp = Path(tmp)
        duplicate_gzip = tmp / "duplicate.json.gz"
        duplicate_gzip.write_bytes(gzip.compress(b'{"x":0,"x":1}'))
        reject("gzip duplicate JSON key", lambda: load_json(duplicate_gzip), "duplicate JSON key")
        central = tmp / "central"
        central.mkdir()
        for filename in ("center_upper_certificate.json", "center_lower_5_certificate.json",
                         "center_lower_7_certificate.json"):
            shutil.copyfile(ROOT / "certificates" / filename, central / filename)
        upper = central / "center_upper_certificate.json"
        raw, count = re.subn(r'"bound":\s*3', '"bound": 1, "bound": 3',
                            upper.read_text(), count=1)
        require(count == 1, "central ambiguity fixture not constructed")
        upper.write_text(raw)
        local = tmp / "ambiguous_local.json"
        raw, count = re.subn(r'"rank_upper_bound":\s*(\d+)',
                            r'"rank_upper_bound": 0, "rank_upper_bound": \1',
                            (ROOT / "certificates/local_certificate.json").read_text(), count=1)
        require(count == 1, "local ambiguity fixture not constructed")
        local.write_text(raw)

        def cli_reject(label, script, arguments, expected, absent=None):
            command = [sys.executable, "-B"]
            if sys.flags.optimize:
                command += ["-" + "O" * sys.flags.optimize]
            command += [str(ROOT / "code" / script), *map(str, arguments)]
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            require(result.returncode != 0 and expected in result.stderr,
                    f"{label}: expected rejection missing: {result.stdout[-300:]} {result.stderr[-500:]}")
            if absent is not None:
                require(not absent.exists(), f"{label}: output created before rejection")
            cases.append({"case": label, "result": "REJECTED"})

        cli_reject("central checker rejects bad-first/correct-last duplicate", "verify_center_certificate.py",
                   ["--directory", central, "--output", tmp / "center-output.json"],
                   "duplicate JSON key", tmp / "center-output.json")
        cli_reject("local checker rejects bad-first/correct-last duplicate", "check_local_certificate.py",
                   ["--certificate", local, "--output", tmp / "local-output.json"],
                   "duplicate JSON key", tmp / "local-output.json")

        for label, path in (
            ("package root", ROOT), ("package ancestor", ROOT.parent),
            *(("protected " + name, ROOT / name) for name in
              ("code", "certificates", "source_input", "proofs", "assets", "results")),
            ("new child of protected directory", ROOT / "results/not-created"),
            ("dot-dot alias", ROOT / "code/../results"),
        ):
            reject("directory preflight: " + label,
                   lambda path=path: guard_output_directory(path), "overlaps protected input")
        foreign = tmp / "foreign-input.json"
        foreign.write_text('{"input": true}')
        reject("explicit external input file", lambda: guard_output_file(foreign, inputs=(foreign,)),
               "overlaps protected input")
        reject("output contains explicit input", lambda: guard_output_directory(tmp, inputs=(foreign,)),
               "overlaps protected input")
        external_root = tmp / "external-package"
        external_root.mkdir()
        external_input = external_root / "existing-input.json"
        external_input.write_text('{"preserve": true}')
        external_hash = hashlib.sha256(external_input.read_bytes()).hexdigest()
        (external_root / "MANIFEST.sha256").write_text(external_hash + "  existing-input.json\n")
        cli_reject("external manifest protects its listed input", "verify_manifest.py",
                   ["--root", external_root, "--output", external_input], "overlaps protected input")
        require(hashlib.sha256(external_input.read_bytes()).hexdigest() == external_hash,
                "external manifest checker changed its own input")
        alias = tmp / "results-alias"
        alias.symlink_to(ROOT / "results", target_is_directory=True)
        reject("symlink alias of results", lambda: guard_output_directory(alias), "overlaps protected input")
        reject("file through symlink parent", lambda: guard_output_file(alias / "verification.json"),
               "overlaps protected input")
        hardlink = tmp / "aliased-certificate.json"
        os.link(ROOT / "certificates/local_certificate.json", hardlink)
        reject("hard link to input file", lambda: guard_output_file(hardlink), "aliases protected input")
        tree = tmp / "output-tree"
        tree.mkdir()
        (tree / "nested-link").symlink_to(ROOT / "results", target_is_directory=True)
        reject("nested output symlink", lambda: guard_output_directory(tree), "contains a symlink")
        (tree / "nested-link").unlink()
        os.link(ROOT / "certificates/local_certificate.json", tree / "nested-hardlink")
        reject("nested output hard link", lambda: guard_output_directory(tree), "aliases protected input")

        target = ROOT / "certificates/local_certificate.json"
        full = ROOT / "results/complete_certificate.json.gz"
        for script, arguments in (
            ("reproduce_all.py", ["--output", ROOT / "results"]),
            ("run_verification.py", ["--output", ROOT / "results"]),
            ("build_center_certificate.py", ["--output", ROOT / "certificates"]),
            ("build_local_certificate.py", ["--output", target]),
            ("verify_certificate.py", [full, "--output", full]),
            ("verify_center_certificate.py", ["--output", target]),
            ("check_local_certificate.py", ["--output", target]),
            ("review_center_local.py", ["--engine", ROOT / "source_input/review_engine.py",
                                        "--directory", ROOT / "certificates", "--output", target]),
            ("run_mutations.py", [full, "--output", target]),
            ("test_center_hardening.py", ["--output", target]),
            ("mutation_check.py", ["--output", target]),
            ("scope_checks.py", ["--output", target]),
            ("verify_center_refinements.py", ["--output", target]),
            ("compute_center_costs.py", ["--output", target]),
            ("test_center_refinements.py", ["--output", target]),
            ("build_optimal_actions_certificate.py", ["--output", target]),
            ("verify_optimal_actions.py", ["--output", target]),
            ("test_optimal_actions_hardening.py", ["--output", target]),
            ("verify_history_reduction.py", ["--output", target]),
            ("verify_line_engine.py", ["--output", target]),
            ("build_history15_certificate.py", ["--output", target]),
            ("verify_history15_certificate.py", ["--output", target]),
            ("test_history15_hardening.py", ["--output", target]),
            ("verify_history15_independent.py", ["--output", target]),
            ("verify_history15_family.py", ["--output", target]),
            ("verify_manifest.py", ["--output", target]),
        ):
            cli_reject("CLI output collision: " + script, script, arguments, "overlaps protected input")
        safe = tmp / "safe-new-output"
        require(guard_output_directory(safe) == safe and not safe.exists(),
                "safe preflight should not create a directory")
        safe_file = tmp / "safe-new.json"
        require(guard_output_file(safe_file) == safe_file and not safe_file.exists(),
                "safe preflight should not create a file")
    require(all(p.exists() and hashlib.sha256(p.read_bytes()).hexdigest() == digest
                for p, digest in before.items()), "distributed input changed during regression")
    return {"status": "PASS", "optimization": sys.flags.optimize,
            "rejection_cases": len(cases), "cases": cases,
            "positive_checks": ["ordinary nested JSON accepted", "separate output paths accepted",
                                "preflight does not create output", "distributed inputs unchanged"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = guard_output_file(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    report = run(output.parent)
    output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "cases"}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
