#!/usr/bin/env python3
"""Split leanchecker runner with exact --verbose coverage assertions and peak RAM tracking.

Why split?
In Lean 4.35.0, `LeanChecker.lean` spawns one `IO.asTask (replayFromImports m)` per matched
module in a single process, and `target.isPrefixOf m` matches every submodule under a prefix.
Running `leanchecker Abalone` therefore queues all 108 `Abalone` modules in one process (which
exceeds available RAM with default threads and peaked at 21.81 GB / 8h 31m even at 1 thread).

This runner:
- Discovers all built `.olean` modules under `AbstractGame` and `Abalone` and verifies that
  every module reachable from `AbstractGame.lean` and `Abalone.lean` is built. For
  `--target full` the two sets must be equal, as they are after a clean `lake build`.
- Runs heavy modules (high `.olean` size or known heavy `decide +kernel` modules) in isolated
  standalone `leanchecker --verbose` processes so the OS reclaims memory after each one, and
  batches lighter modules into small `leanchecker --verbose` processes.
- Sets `LEAN_NUM_THREADS` explicitly: standalone heavy runs use `--standalone-threads`
  (default 1, preventing concurrent intra-module chunk replay from multiplying peak RAM), while
  multi-module light batches use `--threads` (default 2, capping concurrent in-process working set).
- Parses `replaying <Module>` lines from `--verbose` output across every process and asserts
  100% module coverage with ZERO omissions and ZERO silent errors.
- Measures exact child-process peak RAM on Windows (`GetProcessMemoryInfo` /
  `PeakWorkingSetSize`) and POSIX (`os.wait4` / `ru_maxrss`), and on Windows also the peak
  commit charge (`PeakPagefileUsage`), which is the larger figure when planning memory.
- Logs one SHA-256 digest of the `.lean` sources and one of the `.olean` files it covers, and
  fails if any of these files changes during the run. `--json PATH` also writes every hash.

It does not build. Run `lake build` first: the hashes say which files were replayed, and only
`lake build` establishes that the `.olean` files come from the present sources.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

if sys.platform == "win32":
    import ctypes.wintypes as wt
else:
    import resource  # noqa: F401  (standard POSIX module; os.wait4 uses same rusage struct)


GIB = 1024 ** 3
GB = 1000 ** 3
HEAVY_OLEAN_BYTES = 1024 * 1024  # Promote any Abalone.* module >= 1 MiB to standalone.

# Modules known to have large .olean files or heavy kernel reduction / peak RAM.
HEAVY_MODULES = frozenset({
    # Top .olean files (>= 1 MiB at baseline)
    "Abalone.RawPreservation",
    "Abalone.SearchSolution",
    "Abalone.CenterCertificate",
    "Abalone.XBaseGeometry",
    "Abalone.StructuralArgument",
    "Abalone.StructuralChapter",
    "Abalone.RGeometry",
    "Abalone.StrongHuman",
    "Abalone.UpperSearch",
    "Abalone.StructuralDistanceMap",
    "Abalone.RBaseGates",
    "Abalone.StructuralProse",
    "Abalone.EBDefense",
    "Abalone.RMemory",
    "Abalone.UpperHuman",
    "Abalone.DistanceLowerMap",
    # High-CPU / high-RAM decide+kernel modules (< 1 MiB .olean)
    "Abalone.StrongSolution",
    "Abalone.StructuralDNB",
    "Abalone.StructuralSDefense",
    "Abalone.StructuralClasses",
    "Abalone.StructuralEDirect",
    "Abalone.StructuralDNS",
    "Abalone.StructuralSCurrent",
    "Abalone.StructuralProseRest",
    "Abalone.StructuralRound",
    "Abalone.SDefense",
    "Abalone.RStartOuter",
    "Abalone.RStartCentral",
    "Abalone.LowerHuman",
    "Abalone.ImmediateCertificate",
    "Abalone.REntryCertificate",
    "Abalone.RBaseCertificate",
    "Abalone.MaximumTwelve",
    # Promoted from light batches to cap --target full and --target core peak RAM
    "Abalone.CenterLowerLines",
    "Abalone.DistanceLowerLines",
    "Abalone.LevelRepFamilies",
    "Abalone.RSourceFamilies",
    "Abalone.DistanceColorRepFamilies",
    "Abalone.StructuralChapterFamilies",
    "Abalone.StartPosition",
    "Abalone.XBaseCertificate",
    "Abalone.RGateCertificate",
    "Abalone.Distance",
    "Abalone.RTIFoundationGeometry",
    "Abalone.LowerPrincipal",
    "Abalone.RTIGeometry",
    "Abalone.LowerDodge",
    "Abalone.StructuralNamed",
    "Abalone.RSourceMatch",
})

CORE_ROOTS = ("Abalone.StrongHuman", "Abalone.UpperHuman")
SMOKE_ABALONE_MODULES = (
    "Abalone.RawPreservation",
    "Abalone.RGeometry",
    "Abalone.RawValidity",
    "Abalone.RuleEquivalence",
)
REPLAYING_RE = re.compile(r"^replaying\s+(\S+)\s*$")
# `import M`, with the module-system modifiers `public`, `meta` and `all`.
IMPORT_RE = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$")
IMPORT_LIKE_RE = re.compile(r"^(?:(?:public|meta|private)\s+)*import\b")


@dataclass(frozen=True)
class RunUnit:
    label: str
    kind: str  # "standalone" or "batch"
    cli_args: tuple[str, ...]
    expected_modules: frozenset[str]


@dataclass(frozen=True)
class RunResult:
    unit: RunUnit
    threads: int
    returncode: int
    wall_seconds: float
    peak_ram_bytes: int
    peak_commit_bytes: int | None  # Windows only
    replayed_modules: tuple[str, ...]


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0:
            if text.startswith("/-", i):
                depth = 1
                i += 2
            elif text.startswith("--", i):
                nl = text.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                out.append(text[i])
                i += 1
        else:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
    if depth != 0:
        raise ValueError("Unterminated Lean block comment while parsing source")
    return "".join(out)


def module_source_path(formal_dir: Path, mod: str) -> Path:
    return formal_dir.joinpath(*mod.split(".")).with_suffix(".lean")


def module_olean_path(olean_dir: Path, mod: str) -> Path:
    return olean_dir.joinpath(*mod.split(".")).with_suffix(".olean")


def parse_imports(formal_dir: Path, mod: str) -> list[str]:
    src = module_source_path(formal_dir, mod)
    if not src.is_file():
        return []
    stripped = strip_lean_comments(src.read_text(encoding="utf-8"))
    imports: list[str] = []
    for line in stripped.splitlines():
        s = line.strip()
        if not s:
            continue
        m = IMPORT_RE.match(s)
        if m:
            imports.append(m.group(1))
        elif IMPORT_LIKE_RE.match(s):
            raise RuntimeError(f"Unrecognised import line in {src}: {s!r}")
    return imports


def olean_parts(olean_dir: Path, mod: str) -> list[Path]:
    """The `.olean` file and, for `module` files, the companion parts leanchecker also reads."""
    base = module_olean_path(olean_dir, mod)
    extra = [base.with_name(base.name + suffix) for suffix in (".server", ".private")]
    return [base, *(p for p in extra if p.is_file())]


def hash_modules(formal_dir: Path, olean_dir: Path, mods: set[str]) -> dict[str, dict[str, str]]:
    """SHA-256 of the source and of the compiled file(s) of each module."""
    out: dict[str, dict[str, str]] = {}
    for mod in sorted(mods):
        src = hashlib.sha256(module_source_path(formal_dir, mod).read_bytes()).hexdigest()
        olean = hashlib.sha256()
        for p in olean_parts(olean_dir, mod):
            olean.update(p.read_bytes())
        out[mod] = {"lean": src, "olean": olean.hexdigest()}
    return out


def hash_digest(hashes: dict[str, dict[str, str]], kind: str) -> str:
    """One digest of the lines `<sha256>  <module>`, sorted by module."""
    text = "".join(f"{hashes[m][kind]}  {m}\n" for m in sorted(hashes))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_pure_import_umbrella(formal_dir: Path, olean_dir: Path, mod: str) -> list[str]:
    """Verify an umbrella root (e.g. `Abalone`) contains ONLY `import` lines and 0 declarations."""
    src = module_source_path(formal_dir, mod)
    if not src.is_file():
        raise RuntimeError(f"Missing umbrella source file: {src}")
    olean = module_olean_path(olean_dir, mod)
    if not olean.is_file():
        raise RuntimeError(f"Missing umbrella .olean file: {olean}")
    stripped = strip_lean_comments(src.read_text(encoding="utf-8"))
    imports: list[str] = []
    for lineno, raw_line in enumerate(stripped.splitlines(), 1):
        line = raw_line.strip()
        if not line:
            continue
        m = IMPORT_RE.match(line)
        if not m:
            raise RuntimeError(
                f"Umbrella module {mod} ({src}:{lineno}) contains non-import content: {line!r}. "
                f"Cannot skip bare prefix replay unless the umbrella has 0 declarations."
            )
        imports.append(m.group(1))
    if not imports:
        raise RuntimeError(f"Umbrella module {mod} ({src}) has no imports")
    return imports


def compute_import_closure(formal_dir: Path, roots: list[str]) -> set[str]:
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        if not module_source_path(formal_dir, mod).is_file():
            continue
        seen.add(mod)
        stack.extend(parse_imports(formal_dir, mod))
    return seen


def discover_built_modules(formal_dir: Path) -> tuple[Path, dict[str, int], set[str]]:
    """Discover all built `.olean` files under `AbstractGame` and `Abalone`."""
    olean_dir = formal_dir / ".lake" / "build" / "lib" / "lean"
    if not olean_dir.is_dir():
        raise RuntimeError(
            f"Built .olean directory does not exist: {olean_dir}. Run `lake build` first."
        )
    built: dict[str, int] = {}
    for p in sorted(olean_dir.rglob("*.olean")):
        rel = p.relative_to(olean_dir).with_suffix("")
        mod = ".".join(rel.parts)
        root = rel.parts[0]
        if root not in ("AbstractGame", "Abalone"):
            raise RuntimeError(f"Unexpected built module outside AbstractGame/Abalone: {mod}")
        if not module_source_path(formal_dir, mod).is_file():
            raise RuntimeError(f"Built .olean has no corresponding .lean source: {mod} ({p})")
        built[mod] = p.stat().st_size

    if not built:
        raise RuntimeError(f"No .olean files found under {olean_dir}")

    root_closure = compute_import_closure(formal_dir, ["AbstractGame", "Abalone"])
    missing = sorted(root_closure - set(built))
    if missing:
        raise RuntimeError(
            f"Modules imported by AbstractGame/Abalone are missing built .oleans: {missing}"
        )
    return olean_dir, built, root_closure


def is_heavy(mod: str, size_bytes: int) -> bool:
    return mod in HEAVY_MODULES or (mod.startswith("Abalone.") and size_bytes >= HEAVY_OLEAN_BYTES)


def build_units_for_modules(
    explicit_modules: set[str],
    built: dict[str, int],
    batch_size: int,
    include_abstract_umbrella: bool = False,
) -> list[RunUnit]:
    """Partition modules into standalone heavy runs and small light batches with zero prefix overlap."""
    units: list[RunUnit] = []
    remaining = set(explicit_modules)

    if include_abstract_umbrella:
        abs_mods = frozenset(m for m in remaining if m == "AbstractGame" or m.startswith("AbstractGame."))
        if abs_mods:
            # Running `AbstractGame` replays all 19 AbstractGame modules (including root `AbstractGame`).
            all_built_abs = frozenset(m for m in built if m == "AbstractGame" or m.startswith("AbstractGame."))
            if abs_mods != all_built_abs:
                raise RuntimeError(
                    "Internal error: AbstractGame umbrella requested without full AbstractGame module set"
                )
            units.append(
                RunUnit(
                    label="AbstractGame (all 19 modules)",
                    kind="batch",
                    cli_args=("AbstractGame",),
                    expected_modules=all_built_abs,
                )
            )
            remaining -= all_built_abs

    # Verify no bare umbrella prefixes remain in `remaining` (which would trigger prefix expansion).
    for prefix in ("AbstractGame", "Abalone"):
        if prefix in remaining:
            raise RuntimeError(
                f"Bare prefix module {prefix!r} cannot be scheduled alongside submodules without explicit handling"
            )

    # Check for any unexpected submodule prefix collisions inside `remaining`.
    sorted_rem = sorted(remaining)
    for m in sorted_rem:
        if any(other != m and other.startswith(m + ".") for other in built):
            raise RuntimeError(
                f"Module {m!r} is a prefix of another built module; refusing ambiguous leanchecker call"
            )

    heavy = sorted(
        (m for m in remaining if is_heavy(m, built[m])),
        key=lambda m: (-built[m], m),
    )
    light = sorted(m for m in remaining if m not in heavy)

    for m in heavy:
        units.append(
            RunUnit(
                label=m,
                kind="standalone",
                cli_args=(m,),
                expected_modules=frozenset((m,)),
            )
        )

    for idx in range(0, len(light), batch_size):
        chunk = tuple(light[idx : idx + batch_size])
        batch_no = idx // batch_size + 1
        units.append(
            RunUnit(
                label=f"light-batch-{batch_no:02d} ({len(chunk)} mods: {chunk[0]}..{chunk[-1]})",
                kind="batch",
                cli_args=chunk,
                expected_modules=frozenset(chunk),
            )
        )

    return units


def resolve_plan(
    formal_dir: Path,
    olean_dir: Path,
    built: dict[str, int],
    target: str | None,
    custom_modules: list[str] | None,
    batch_size: int,
) -> tuple[str, set[str], dict[str, list[str]], list[RunUnit]]:
    """Return (plan_name, total_accounted_modules, verified_umbrellas, run_units)."""
    verified_umbrellas: dict[str, list[str]] = {}

    if custom_modules is not None:
        requested = set(custom_modules)
        unknown = sorted(m for m in requested if m not in built)
        if unknown:
            raise RuntimeError(f"Requested modules not found in built .oleans: {unknown}")
        include_abs_umbrella = False
        expanded: set[str] = set()
        for m in sorted(requested):
            if m == "AbstractGame":
                include_abs_umbrella = True
                expanded |= {b for b in built if b == "AbstractGame" or b.startswith("AbstractGame.")}
            elif m == "Abalone":
                umbrella_imports = verify_pure_import_umbrella(formal_dir, olean_dir, "Abalone")
                verified_umbrellas["Abalone"] = umbrella_imports
                expanded |= {b for b in built if b.startswith("Abalone.")}
            else:
                expanded.add(m)
        if include_abs_umbrella:
            expanded |= {b for b in built if b == "AbstractGame" or b.startswith("AbstractGame.")}
        if "Abalone" in verified_umbrellas:
            missing_imp = sorted(set(verified_umbrellas["Abalone"]) - expanded)
            if missing_imp:
                raise RuntimeError(f"Abalone.lean imports missing from plan: {missing_imp}")
        units = build_units_for_modules(
            expanded, built, batch_size, include_abstract_umbrella=include_abs_umbrella
        )
        total_accounted = set(expanded) | set(verified_umbrellas)
        return "custom", total_accounted, verified_umbrellas, units

    assert target is not None
    if target == "full":
        umbrella_imports = verify_pure_import_umbrella(formal_dir, olean_dir, "Abalone")
        verified_umbrellas["Abalone"] = umbrella_imports
        replayable = set(built) - {"Abalone"}
        missing_imp = sorted(set(umbrella_imports) - replayable)
        if missing_imp:
            raise RuntimeError(f"Abalone.lean imports missing from replayable set: {missing_imp}")
        units = build_units_for_modules(
            replayable, built, batch_size, include_abstract_umbrella=True
        )
        return "full", set(built), verified_umbrellas, units

    if target == "core":
        core_mods = compute_import_closure(formal_dir, list(CORE_ROOTS))
        missing = sorted(core_mods - set(built))
        if missing:
            raise RuntimeError(f"Core closure modules missing built .oleans: {missing}")
        units = build_units_for_modules(
            core_mods, built, batch_size, include_abstract_umbrella=False
        )
        return "core", core_mods, verified_umbrellas, units

    if target == "smoke":
        abs_mods = {m for m in built if m == "AbstractGame" or m.startswith("AbstractGame.")}
        smoke_extra = set(SMOKE_ABALONE_MODULES)
        missing = sorted(smoke_extra - set(built))
        if missing:
            raise RuntimeError(f"Smoke modules missing built .oleans: {missing}")
        smoke_mods = abs_mods | smoke_extra
        units = build_units_for_modules(
            smoke_mods, built, batch_size, include_abstract_umbrella=True
        )
        return "smoke", smoke_mods, verified_umbrellas, units

    raise ValueError(f"Unknown target: {target}")


def get_lake_env_and_leanchecker(formal_dir: Path, lake_cmd: str) -> tuple[dict[str, str], str]:
    lake_exe = shutil.which(lake_cmd)
    if not lake_exe:
        raise RuntimeError(f"Could not find `lake` executable: {lake_cmd!r}")
    probe = subprocess.run(
        [lake_exe, "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
        cwd=formal_dir,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if probe.returncode != 0:
        raise RuntimeError(
            f"`lake env` failed with exit code {probe.returncode}:\n{probe.stderr or probe.stdout}"
        )
    env = json.loads(probe.stdout)
    lc_exe = shutil.which("leanchecker", path=env.get("PATH"))
    if not lc_exe:
        raise RuntimeError("Could not find `leanchecker` in `lake env` PATH")
    return env, lc_exe


if sys.platform == "win32":
    class _PROCESS_MEMORY_COUNTERS_EX(ctypes.Structure):
        _fields_ = [
            ("cb", wt.DWORD),
            ("PageFaultCount", wt.DWORD),
            ("PeakWorkingSetSize", ctypes.c_size_t),
            ("WorkingSetSize", ctypes.c_size_t),
            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPagedPoolUsage", ctypes.c_size_t),
            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
            ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
            ("PagefileUsage", ctypes.c_size_t),
            ("PeakPagefileUsage", ctypes.c_size_t),
            ("PrivateUsage", ctypes.c_size_t),
        ]

    _psapi = ctypes.WinDLL("psapi", use_last_error=True)
    _psapi.GetProcessMemoryInfo.argtypes = [
        wt.HANDLE,
        ctypes.POINTER(_PROCESS_MEMORY_COUNTERS_EX),
        wt.DWORD,
    ]
    _psapi.GetProcessMemoryInfo.restype = wt.BOOL


def run_process_with_peak_ram(
    cmd: list[str], cwd: Path, env: dict[str, str]
) -> tuple[int, float, int, int | None, str]:
    """Return (returncode, wall_seconds, peak_ram_bytes, peak_commit_bytes, combined_output)."""
    t0 = time.perf_counter()
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        stdin=subprocess.DEVNULL,
        text=True,
        encoding="utf-8",
        errors="replace",
    )

    if sys.platform == "win32":
        out, _ = proc.communicate()
        wall = time.perf_counter() - t0
        counters = _PROCESS_MEMORY_COUNTERS_EX()
        counters.cb = ctypes.sizeof(counters)
        ok = _psapi.GetProcessMemoryInfo(
            wt.HANDLE(int(proc._handle)), ctypes.byref(counters), counters.cb
        )
        if not ok:
            err = ctypes.get_last_error()
            raise RuntimeError(f"GetProcessMemoryInfo failed (winerror={err}) for {cmd}")
        return (
            proc.returncode,
            wall,
            int(counters.PeakWorkingSetSize),
            int(counters.PeakPagefileUsage),
            out,
        )

    # POSIX: drain pipe first (avoids deadlock), then reap this exact child via os.wait4.
    assert proc.stdout is not None
    try:
        out = proc.stdout.read()
    finally:
        proc.stdout.close()
    _, status, rusage = os.wait4(proc.pid, 0)
    wall = time.perf_counter() - t0
    rc = os.waitstatus_to_exitcode(status)
    proc.returncode = rc
    # macOS reports ru_maxrss in bytes; Linux and BSD report KiB.
    peak_bytes = int(rusage.ru_maxrss) if sys.platform == "darwin" else int(rusage.ru_maxrss) * 1024
    return rc, wall, peak_bytes, None, out


def execute_unit(
    unit: RunUnit,
    formal_dir: Path,
    leanchecker_exe: str,
    base_env: dict[str, str],
    threads: int,
) -> RunResult:
    run_env = dict(base_env)
    run_env["LEAN_NUM_THREADS"] = str(threads)
    cmd = [leanchecker_exe, "--verbose", *unit.cli_args]
    rc, wall, peak_bytes, commit_bytes, output = run_process_with_peak_ram(cmd, formal_dir, run_env)

    replayed: list[str] = []
    for line in output.splitlines():
        m = REPLAYING_RE.match(line.strip())
        if m:
            replayed.append(m.group(1))

    if rc != 0:
        tail = "\n".join(output.splitlines()[-40:])
        raise RuntimeError(
            f"leanchecker FAILED (exit={rc}) on {unit.label} (cmd={cmd}):\n{tail}"
        )

    if len(replayed) != len(set(replayed)):
        raise RuntimeError(
            f"Duplicate module replay reported by leanchecker in {unit.label}: {replayed}"
        )
    replayed_set = set(replayed)
    if replayed_set != unit.expected_modules:
        missing = sorted(unit.expected_modules - replayed_set)
        extra = sorted(replayed_set - unit.expected_modules)
        raise RuntimeError(
            f"Replay coverage mismatch in {unit.label}: "
            f"expected={len(unit.expected_modules)}, replayed={len(replayed_set)}, "
            f"missing={missing}, extra={extra}"
        )

    return RunResult(
        unit=unit,
        threads=threads,
        returncode=rc,
        wall_seconds=wall,
        peak_ram_bytes=peak_bytes,
        peak_commit_bytes=commit_bytes,
        replayed_modules=tuple(replayed),
    )


def fmt_ram(num_bytes: int) -> str:
    return f"{num_bytes / GB:.3f} GB ({num_bytes / GIB:.3f} GiB)"


def fmt_commit(num_bytes: int | None) -> str:
    return "n/a" if num_bytes is None else fmt_ram(num_bytes)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--target",
        choices=("full", "core", "smoke"),
        help="Verification target: full (every module of the two libraries; stray .olean files are an error), core (Route B StrongHuman+UpperHuman closure), smoke (fast 23-module end-to-end check).",
    )
    group.add_argument(
        "--modules",
        nargs="+",
        metavar="MOD",
        help="Explicit list of module names to replay.",
    )
    parser.add_argument(
        "--threads",
        type=int,
        default=2,
        help="Value for LEAN_NUM_THREADS on multi-module light batches (default: 2, to cap concurrent RAM).",
    )
    parser.add_argument(
        "--standalone-threads",
        type=int,
        default=1,
        help="Value for LEAN_NUM_THREADS on standalone heavy runs (default: 1, to cap intra-module chunk peak RAM).",
    )
    parser.add_argument(
        "--batch-size",
        type=int,
        default=4,
        help="Number of light modules per batched leanchecker process (default: 4, to cap concurrent in-process RAM).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Print the verified execution plan and coverage assertions without running leanchecker.",
    )
    parser.add_argument(
        "--json",
        type=Path,
        help="After a PASS, write the plan, per-module SHA-256 values and per-run measurements here (UTF-8).",
    )
    parser.add_argument(
        "--formal-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to the Lean formal/ directory (default: directory containing this script).",
    )
    parser.add_argument(
        "--lake",
        default="lake",
        help="Lake executable name or path (default: lake).",
    )
    args = parser.parse_args(argv)

    if args.threads < 1:
        parser.error("--threads must be >= 1")
    if args.standalone_threads < 1:
        parser.error("--standalone-threads must be >= 1")
    if args.batch_size < 1:
        parser.error("--batch-size must be >= 1")
    target = args.target
    if target is None and args.modules is None:
        target = "full"

    formal_dir = args.formal_dir.resolve()
    olean_dir, built, root_closure = discover_built_modules(formal_dir)
    stray = sorted(set(built) - root_closure)
    if target == "full" and stray:
        raise RuntimeError(
            f"Built modules that no library root imports: {stray}. `lake build` does not make them, "
            "so --target full would not match a clean build. Remove their files from .lake/build/lib/lean."
        )
    plan_name, total_accounted, verified_umbrellas, units = resolve_plan(
        formal_dir, olean_dir, built, target, args.modules, args.batch_size
    )

    # Assert planned coverage before running anything.
    planned_replayed: set[str] = set()
    for unit in units:
        overlap = planned_replayed & unit.expected_modules
        if overlap:
            raise RuntimeError(f"Internal error: module scheduled twice: {sorted(overlap)}")
        planned_replayed |= unit.expected_modules

    expected_replayable = total_accounted - set(verified_umbrellas)
    if planned_replayed != expected_replayable:
        missing = sorted(expected_replayable - planned_replayed)
        extra = sorted(planned_replayed - expected_replayable)
        raise RuntimeError(f"Plan coverage mismatch: missing={missing}, extra={extra}")

    standalone_count = sum(1 for u in units if u.kind == "standalone")
    batch_count = sum(1 for u in units if u.kind == "batch")
    built_not_in_root = sorted(set(built) - root_closure)

    print(
        f"=== run_leanchecker.py | target={plan_name} | "
        f"standalone_threads={args.standalone_threads} | batch_threads={args.threads} | "
        f"batch_size={args.batch_size} | dry_run={args.dry_run} ===",
        flush=True,
    )
    print(
        f"Discovered built .oleans: {len(built)} "
        f"(root import closure={len(root_closure)}, extra built={built_not_in_root})",
        flush=True,
    )
    print(
        f"Target coverage: {len(total_accounted)} modules "
        f"({len(planned_replayed)} replayed via leanchecker across {len(units)} runs: "
        f"{standalone_count} standalone + {batch_count} batches"
        + (
            f"; {len(verified_umbrellas)} pure-import umbrella(s) statically verified 0-decl: "
            f"{sorted(verified_umbrellas)}"
            if verified_umbrellas
            else ""
        )
        + ")",
        flush=True,
    )

    hashes = hash_modules(formal_dir, olean_dir, total_accounted)
    digests = {kind: hash_digest(hashes, kind) for kind in ("lean", "olean")}
    print(
        f"SHA-256 digests of {len(hashes)} covered modules: "
        f".lean={digests['lean']} .olean={digests['olean']}",
        flush=True,
    )

    if args.dry_run:
        for idx, unit in enumerate(units, 1):
            unit_threads = args.standalone_threads if unit.kind == "standalone" else args.threads
            size_sum = sum(built[m] for m in unit.expected_modules)
            print(
                f"  [{idx:02d}/{len(units):02d}] {unit.kind:10s} thr={unit_threads} "
                f"mods={len(unit.expected_modules):2d} "
                f"olean={size_sum / (1024 * 1024):6.3f} MiB | {unit.label} | "
                f"args={' '.join(unit.cli_args)}",
                flush=True,
            )
        print(
            f"DRY-RUN PASS: {len(planned_replayed)}/{len(expected_replayable)} replayable modules "
            f"+ {len(verified_umbrellas)} verified pure-import umbrella(s) = "
            f"{len(total_accounted)}/{len(total_accounted)} accounted (0 omissions).",
            flush=True,
        )
        return 0

    base_env, leanchecker_exe = get_lake_env_and_leanchecker(formal_dir, args.lake)
    print(f"Using leanchecker: {leanchecker_exe}", flush=True)

    t_all = time.perf_counter()
    results: list[RunResult] = []
    all_replayed: set[str] = set()

    for idx, unit in enumerate(units, 1):
        unit_threads = args.standalone_threads if unit.kind == "standalone" else args.threads
        res = execute_unit(unit, formal_dir, leanchecker_exe, base_env, unit_threads)
        results.append(res)
        dup = all_replayed & set(res.replayed_modules)
        if dup:
            raise RuntimeError(f"Cross-run duplicate replay detected: {sorted(dup)}")
        all_replayed |= set(res.replayed_modules)
        print(
            f"  [{idx:02d}/{len(units):02d}] {unit.kind:10s} thr={res.threads} "
            f"mods={len(res.replayed_modules):2d} "
            f"wall={res.wall_seconds:7.3f}s peak_ram={fmt_ram(res.peak_ram_bytes)} "
            f"peak_commit={fmt_commit(res.peak_commit_bytes)} exit={res.returncode} | "
            f"{unit.label}",
            flush=True,
        )

    total_wall = time.perf_counter() - t_all
    if all_replayed != expected_replayable:
        missing = sorted(expected_replayable - all_replayed)
        extra = sorted(all_replayed - expected_replayable)
        raise RuntimeError(
            f"FINAL COVERAGE ASSERTION FAILED: missing={missing}, extra={extra}"
        )
    if (all_replayed | set(verified_umbrellas)) != total_accounted:
        raise RuntimeError("FINAL ACCOUNTED MODULE SET MISMATCH")

    if hash_modules(formal_dir, olean_dir, total_accounted) != hashes:
        raise RuntimeError("A covered .lean or .olean file changed during the replay")

    peak_run = max(results, key=lambda r: r.peak_ram_bytes)
    commits = [r for r in results if r.peak_commit_bytes is not None]
    peak_commit = max(commits, key=lambda r: r.peak_commit_bytes) if commits else None
    if args.json is not None:
        report = {
            "status": "PASS",
            "target": plan_name,
            "leanchecker": Path(leanchecker_exe).parent.parent.name,
            "standalone_threads": args.standalone_threads,
            "batch_threads": args.threads,
            "batch_size": args.batch_size,
            "accounted": len(total_accounted),
            "replayed": len(all_replayed),
            "umbrellas_checked_in_source": sorted(verified_umbrellas),
            "digests": digests,
            "modules": hashes,
            "total_wall_seconds": round(total_wall, 3),
            "runs": [
                {
                    "label": r.unit.label,
                    "kind": r.unit.kind,
                    "threads": r.threads,
                    "modules": sorted(r.replayed_modules),
                    "wall_seconds": round(r.wall_seconds, 3),
                    "peak_ram_bytes": r.peak_ram_bytes,
                    "peak_commit_bytes": r.peak_commit_bytes,
                    "exit": r.returncode,
                }
                for r in results
            ],
        }
        args.json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(
        f"PASS [{plan_name}]: replayed={len(all_replayed)}/{len(expected_replayable)} "
        f"(total accounted={len(total_accounted)}/{len(total_accounted)}, 0 omissions) | "
        f"total_wall={total_wall:.3f}s | "
        f"max_peak_ram={fmt_ram(peak_run.peak_ram_bytes)} (in {peak_run.unit.label})"
        + (
            f" | max_peak_commit={fmt_commit(peak_commit.peak_commit_bytes)} (in {peak_commit.unit.label})"
            if peak_commit
            else ""
        ),
        flush=True,
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
