"""One-command verification of the delivered mathematics and certificates.

Usage: python3 code/reproduce_all.py --output .check
Only the Python standard library is needed. All outputs are separate from the
distributed inputs. The shipped full certificate is checked before rebuilding;
both JSON content and compressed bytes are then compared explicitly.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from io_utils import ROOT, guard_output_directory, load_json
from verify_manifest import verify_manifest

MODES = (("normal", 0), ("O", 1), ("OO", 2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compare_certificates(shipped, regenerated):
    left, right = shipped.read_bytes(), regenerated.read_bytes()
    uncompressed_left, uncompressed_right = gzip.decompress(left), gzip.decompress(right)
    semantic_equal = load_json(shipped) == load_json(regenerated)
    require(semantic_equal and uncompressed_left == uncompressed_right,
            "shipped and regenerated certificate content differs")
    require(left == right, "deterministic gzip certificate bytes differ")
    return {"status": "PASS", "JSON_content_equal": semantic_equal,
            "decompressed_bytes_equal": uncompressed_left == uncompressed_right,
            "compressed_bytes_equal": left == right,
            "compressed_sha256": hashlib.sha256(left).hexdigest(),
            "decompressed_sha256": hashlib.sha256(uncompressed_left).hexdigest()}


def compare_history_against_original(original_path, history_path):
    """Compare two already verified tables; do not infer truth from matching data."""
    original = load_json(original_path)
    history = load_json(history_path)
    expected = {"bgh/cej;B": (11, 15), "fgh/cej;G": (10, 14),
                "fgh/cij;B": (9, 13)}
    report = {"status": "PASS", "F": history["F"],
              "prerequisite": "Both distributed certificates were checked in all three modes before this comparison.",
              "scope": "One fixed saturated set, not all legal accumulated histories.",
              "policies": {}}
    for policy in ("pass", "loss", "draw"):
        left = original["policies"][policy]
        right = history["policies"][policy]["table"]
        require(set(left) == set(right) and len(left) == 8400,
                policy + ": original/history state domains differ")
        value_changes = sorted(s for s in left if left[s]["value"] != right[s]["value"])
        distance_changes = {s: (left[s]["distance"], right[s]["distance"])
                            for s in left if left[s]["distance"] != right[s]["distance"]}
        require(not value_changes and distance_changes == expected,
                policy + ": original/history locality claim failed")
        maximum = max(row["distance"] for row in right.values() if row["distance"] is not None)
        maximizers = sorted(s for s in right if right[s]["distance"] == maximum)
        require(maximum == 15 and maximizers == ["bgh/cej;B"],
                policy + ": incorrect maximum for this fixed saturated set")
        report["policies"][policy] = {
            "states_compared": len(left), "value_changes": value_changes,
            "distance_changes": [{"state": s, "original_distance": pair[0],
                                  "history_distance": pair[1]}
                                 for s, pair in sorted(distance_changes.items())],
            "unchanged_distance_states": len(left) - len(distance_changes),
            "counts": dict(sorted(Counter(row["value"] for row in right.values()).items())),
            "maximum_for_this_F": maximum, "maximizers_for_this_F": maximizers}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / ".check")
    args = parser.parse_args()
    # Preflight and input integrity checks occur before mkdir or child programs.
    output = guard_output_directory(args.output)
    integrity = verify_manifest(ROOT)
    nested_integrity = verify_manifest(ROOT / "source_input")
    output.mkdir(parents=True, exist_ok=True)
    tasks = []

    def dump(name, data):
        (output / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n",
                                   encoding="utf-8")

    def record(label, **metadata):
        tasks.append({"task": label, "status": "PASS", **metadata})
        print(label + ": PASS", flush=True)

    def execute(label, script, arguments, optimization=0):
        command = [sys.executable, "-B"]
        if optimization:
            command.append("-" + "O" * optimization)
        command += [str(ROOT / "code" / script)] + [str(x) for x in arguments]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
        (output / (label + ".stdout.txt")).write_text(result.stdout, encoding="utf-8")
        stderr_path = output / (label + ".stderr.txt")
        if result.stderr:
            stderr_path.write_text(result.stderr, encoding="utf-8")
        elif stderr_path.exists():
            stderr_path.unlink()
        require(result.returncode == 0, f"{label} failed: {result.stderr[-2000:]}")
        record(label, optimization=optimization)

    dump("input_integrity.json", {"package": integrity, "source_input": nested_integrity})
    record("all_recorded_input_hashes")
    shipped = ROOT / "results/complete_certificate.json.gz"
    for suffix, optimization in MODES:
        execute("shipped_certificate_" + suffix, "verify_certificate.py",
                [shipped, "--output", output / ("shipped_certificate_" + suffix + ".json")], optimization)
    history_shipped = ROOT / "certificates/history15_certificate.json.gz"
    history_source = ROOT / "provenance/legal_15ply_history.json"
    for suffix, optimization in MODES:
        execute("history15_certificate_" + suffix, "verify_history15_certificate.py",
                ["--certificate", history_shipped,
                 "--output", output / ("history15_certificate_" + suffix + ".json")], optimization)
    history_locality = compare_history_against_original(shipped, history_shipped)
    dump("history15_vs_original.json", history_locality)
    record("verified_history15_and_original_tables_differ_only_at_three_distances")
    execute("full_recomputation", "run_verification.py", ["--output", output])
    comparison = compare_certificates(shipped, output / "complete_certificate.json.gz")
    dump("shipped_vs_regenerated.json", comparison)
    record("shipped_and_regenerated_JSON_and_gzip_bytes_equal")
    execute("history15_regeneration", "build_history15_certificate.py",
            ["--source", history_source, "--output", output / "history15_certificate.json.gz"])
    history_comparison = compare_certificates(history_shipped, output / "history15_certificate.json.gz")
    dump("history15_shipped_vs_regenerated.json", history_comparison)
    record("history15_shipped_and_regenerated_JSON_and_gzip_bytes_equal")

    for suffix, optimization in MODES:
        def checked(label, script, arguments=()):
            execute(label + "_" + suffix, script,
                    [*arguments, "--output", output / (label + "_" + suffix + ".json")], optimization)
        checked("center", "verify_center_certificate.py", ["--directory", ROOT / "certificates"])
        checked("local_ray", "check_local_certificate.py",
                ["--engine", ROOT / "code/independent_compat.py",
                 "--certificate", ROOT / "certificates/local_certificate.json"])
        checked("center_refinements", "verify_center_refinements.py")
        checked("optimal_actions", "verify_optimal_actions.py")
        checked("history_reduction", "verify_history_reduction.py")
        checked("history15_family", "verify_history15_family.py", ["--history", history_source])
        checked("full_mutations", "run_mutations.py", [shipped])
        checked("center_mutations", "test_center_hardening.py")
        checked("local_mutations", "mutation_check.py")
        checked("center_refinement_mutations", "test_center_refinements.py")
        checked("optimal_action_mutations", "test_optimal_actions_hardening.py")
        checked("history15_mutations", "test_history15_hardening.py", ["--certificate", history_shipped])
        checked("io_hardening", "test_io_hardening.py")

    execute("center_coordinate", "review_center_local.py",
            ["--engine", ROOT / "source_input/review_engine.py", "--directory", ROOT / "certificates",
             "--output", output / "center_coordinate.json"])
    execute("local_coordinate", "check_local_certificate.py",
            ["--engine", ROOT / "source_input/review_engine.py", "--certificate", ROOT / "certificates/local_certificate.json",
             "--output", output / "local_coordinate.json"])
    execute("scope_examples", "scope_checks.py",
            ["--engine", ROOT / "source_input/review_engine.py", "--output", output / "scope_examples.json"])
    execute("center_costs", "compute_center_costs.py", ["--output", output / "center_costs.json"])
    execute("optimal_actions_complete", "verify_optimal_actions.py",
            ["--complete-certificate", shipped, "--output", output / "optimal_actions_complete.json"])
    execute("third_line_engine", "verify_line_engine.py",
            ["--certificate", shipped, "--output", output / "third_line_engine.json"])
    execute("history15_independent", "verify_history15_independent.py",
            ["--history", history_source, "--output", output / "history15_independent.json"])

    from build_center_certificate import upper_markdown, lower_markdown
    load = lambda name: load_json(ROOT / "certificates" / name)
    require(upper_markdown(load("center_upper_certificate.json")) ==
            (ROOT / "proofs/CENTER_STRATEGY_TABLE.ko.md").read_text(encoding="utf-8"),
            "printed upper table/data mismatch")
    require(lower_markdown((load("center_lower_5_certificate.json"), load("center_lower_7_certificate.json"))) ==
            (ROOT / "proofs/CENTER_SHARPNESS_TABLE.ko.md").read_text(encoding="utf-8"),
            "printed lower table/data mismatch")
    record("printed_center_tables_equal_checked_data")

    # Check successful semantics across optimization levels, not just exit codes.
    for label in ("shipped_certificate", "center", "local_ray", "center_refinements",
                  "optimal_actions", "history_reduction", "history15_certificate", "history15_family"):
        baseline = load_json(output / (label + "_normal.json"))
        require(all(load_json(output / (label + "_" + suffix + ".json")) == baseline
                    for suffix in ("O", "OO")), label + ": optimization changed verification result")
    record("normal_O_OO_mathematical_results_equal")

    rejections = {}
    for suffix, _ in MODES:
        rejections[suffix] = {
            "original_full": load_json(output / ("full_mutations_" + suffix + ".json"))["mutations_rejected"],
            "original_center": load_json(output / ("center_mutations_" + suffix + ".json"))["rejected"],
            "original_local": load_json(output / ("local_mutations_" + suffix + ".json"))["mutations_rejected"],
            "new_center": load_json(output / ("center_refinement_mutations_" + suffix + ".json"))["distinct_mutations"],
            "new_optimal_actions": load_json(output / ("optimal_action_mutations_" + suffix + ".json"))["mutation_types"],
            "new_history15": load_json(output / ("history15_mutations_" + suffix + ".json"))["mutation_types"],
            "IO_regression_rejections": load_json(output / ("io_hardening_" + suffix + ".json"))["rejection_cases"],
        }
    require(rejections["normal"] == rejections["O"] == rejections["OO"], "mutation test coverage differs by mode")
    certificate_types = sum(v for k, v in rejections["normal"].items() if k != "IO_regression_rejections")
    require(sum(rejections["normal"][key] for key in ("original_full", "original_center", "original_local")) == 31,
            "original mutation coverage changed")
    report = {
        "status": "PASS", "tasks": tasks, "task_count": len(tasks),
        "modes": [name for name, _ in MODES],
        "original_certificate_mutation_types": 31,
        "original_certificate_mutation_rejections": 93,
        "certificate_mutation_types": certificate_types,
        "certificate_mutation_rejections_all_three_modes": 3 * certificate_types,
        "IO_rejection_cases_per_mode": rejections["normal"]["IO_regression_rejections"],
        "rejection_breakdown": rejections,
        "shipped_certificate_checked_before_recomputation": True,
        "shipped_vs_regenerated": comparison,
        "history15_certificate_checked_before_regeneration": True,
        "history15_shipped_vs_regenerated": history_comparison,
        "history15_vs_original": history_locality,
        "input_manifest_at_run_start": integrity,
        "mathematical_input_hashes": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                     for folder in ("code", "certificates", "proofs", "review_input")
                                     for p in sorted((ROOT / folder).iterdir()) if p.is_file()},
        "history15_source_sha256": hashlib.sha256(history_source.read_bytes()).hexdigest(),
        "scope": "Three supplied/current move implementations; complete original values and exact distances; solver-free local and fixed-F history15 certificates; independent finite-horizon checks of the legal 15-ply example; a proved history family for every k>=3. Natural-language theorem proofs are supplied separately. The maximum over all legal accumulated histories is not determined.",
    }
    dump("ALL_CHECKS.json", report)
    print(f"ALL PASS: {len(tasks)} tasks; {certificate_types} certificate mutation types x 3 modes.", flush=True)


if __name__ == "__main__":
    main()
