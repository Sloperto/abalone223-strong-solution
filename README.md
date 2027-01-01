# A Strong Solution of 2x2x3 Abalone: Verification & Proof Archive (v1.3)

**Version DOI (v1.3):** `10.5281/zenodo.25673884` (`https://doi.org/10.5281/zenodo.25673884`)
**Concept DOI (all versions):** `10.5281/zenodo.24740922` (`https://doi.org/10.5281/zenodo.24740922`)
**Previous Zenodo releases:** `v1.2` (`10.5281/zenodo.24885632`), `v1.1` (`10.5281/zenodo.24748569`), `v1.0` (`10.5281/zenodo.24740923`)
**Author:** Sangseok Lee (Independent Researcher)
**Date:** December 2026

This archive accompanies the manuscript:

> *A Strong Solution of 2x2x3 Abalone: Human-Readable Geometric Proof, Lean 4 Certification, and Repetition Histories*
> (`paper/abalone223.tex`, `output/pdf/abalone223.pdf`, 40 pages)

It is a curated, self-contained, path-preserving snapshot of all Lean 4 sources, Python solvers and verifiers, certificates, replay and cross-check records, and supplementary reply ledgers (both English and Korean) referenced in the manuscript. The run records included are those of the v1.3 library (`verification/lean_v1_3/`), of the integrated replay of v1.2 (`verification/v2_library/`), of the seven route-B units, of `verification/paper_extensions/` and of the October 2026 external cross-check, together with the memory measurements summarized in the unit READMEs; raw memory sample logs are not included. Internal Korean working logs and git history remain outside this archive; accordingly, some retained historical/Korean documents under `formal/`, `proofs/`, `proofs_v2/`, and `verification/` (kept verbatim as SHA-256-pinned inputs to the Lean checkers) contain relative links to private working files outside this archive, whereas `README.md` and `proofs_v2_en/` are fully self-contained.

---

## Changes in v1.3 (from v1.2)

1. **Lighter Lean proofs, same statements.** The proofs of 33 of the 131 `.lean` files were rewritten so that the kernel has less to compute. No statement and no definition of v1.2 changed, one private lemma is gone, and 1,626 helper declarations are new. For instance, that the search of `UpperSearch` reads the moves off the rules correctly (`agree`) was a kernel evaluation over all boards and is now a proof from the definition of the rules. `formal/lakefile.toml` gains `weakLeanArgs = ["-j1"]`.
2. **Kernel replay in small processes (`formal/run_leanchecker.py`).** It calls `leanchecker` for one heavy module or a batch of light ones at a time, fails unless every module of the build is replayed exactly once, and logs SHA-256 digests, working set and commit memory. On the recorded machine (Windows 10, 32 GB) the whole library took 81 minutes and at most 6.00 GB in one process (v1.2 in a single process: 8.5 hours, 21.81 GB), and a build from scratch took 48 minutes and at most 6.1 GB in one process.
3. **One checker for the present library (`verification/lean_v1_3/`).** It compares every declaration of v1.2 (sources in `v1_2_sources.zip`) with the present files, rejects ten tampered sources, runs the static checks of eleven v1.2 checkers unmodified on the v1.2 sources, and, with Lean, a strict build, the audit of 4,032 declarations, the dependency rules and all 262 examples of the v1.2 units. The v1.2 checkers and their records are kept unchanged. They pin the v1.2 files by SHA-256, so run directly on the present `formal/` they fail, as they should.
4. **Manuscript.** Sections 6 and 8 and the module table follow the present library. The build makes 127 modules; v1.2 said 128, counting a scratch file that `lake build` does not compile. Section 8.4 names the AI systems used for this version. The mathematical content is unchanged.

The changes of earlier versions are listed in the `README.md` of those versions.

**Redaction note (since v1.2):** for privacy, the author's local Windows account name was replaced with `<user>` in 17 historical run-record files (the 8 `EXECUTIONS.json` records under `verification/{v2_library, r_brace_gates, r_start_entries, r_start_outer, lower_human, eb_defense, s_strong, upper_human}/records/`, the 6 `{EXECUTIONS,REGRESSIONS}{,_O,_OO}.json` records under `verification/paper_extensions/records/`, and 3 files under `verification/external_crosscheck_20261023/records/`: `local/data/lean_moves.tsv`, `local/kernel/export.err`, `opus/USER_RELAY.ko.md`). No mathematical, numerical, or verification content was altered. In `verification/external_crosscheck_20261023/records/local/SHA256SUMS`, the two affected entries were updated to match the redacted files (original unredacted October 2026 hashes were `3364a86901337435a16da19ba3764ce005f4dec4235ca89b1a0b2b6ff384ce61` for `data/lean_moves.tsv` and `0df7ed96773066674d0e2a41f92e6dbc03189b790e930e86bbbd0dce47986e96` for `kernel/export.err`).

---

## Archive Layout

| Path | Contents |
|---|---|
| `paper/abalone223.tex`, `output/pdf/abalone223.pdf` | Manuscript LaTeX source (pure ASCII) and compiled 40-page PDF. |
| `formal/` | Complete Lean 4 development (`leanprover/lean4:v4.35.0`, no external library): 131 `.lean` files (`AbstractGame`, `Abalone` route A + route B, `Audit.lean`, and three uncompiled scratch probes `RTIProbe.lean`, `RMemoryProbe.lean`, `RulesProbe.lean`), the replay script `run_leanchecker.py`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`. |
| `solve.py`, `verify.py`, `independent.py`, `query.py` | Main retrograde solver, independent verifier, second solver (with 2x2x2 check), and state query tool. Python standard library only. |
| `results/` | Solved state graph (`full_graph.json.gz`), rank certificates (`certificate.json.gz`), tablebase, and summary JSONs. |
| `proofs_v2_en/` | **Verified English tabular reply ledgers** (`01_BRACE_AND_GATES.md`--`05_DISTANCE_UPPER.md`, `README.md`, and standalone verifier `verify_ledgers.py` with 34 built-in negative controls) covering every opponent-reply table indexed in Table 12. Gate names are printed as inline code (`` `<abe>_2` ``) so that Markdown renderers keep them. |
| `proofs_v2/` | Original six Korean reply-ledger chapters (4,698 lines), retained verbatim as SHA-256-pinned inputs to the Lean unit checkers (English section index below). |
| `verification/rare_pairs/` | **Lemma 5.3 rare-outcome-pair certificate** (`local_certificate.json`, 271 states) and standalone read-only checker (`check_proofs.py`, does not read the global tablebase; optional `--output PATH`) + `build_local_certificate.py`. |
| `verification/appendix_d/verify_appD.py` | Read-only script. Compared directly with the Lean sources (all nine compared Lean definition blocks matched verbatim after whitespace normalization): main-text Tables 5, 6, 7 (cols 3-4), 9, the pre-blockade triples of all three BR4 shapes (`RBaseGates.preBlockRows`, Section 3.2 and D.1), the five shuttle states and end-pair move `ij->fg` (`RBaseGates.cycles`/`cycleRule`, Section 3.2 and D.2), and Appendix D (Table 24 all 24 arrival lines, Table 25 all 50 rows against `LowerHuman.rows`, first-use roles, and mirror row numbers), with strict directional pairing checks on every printed move. Checked directly against the printed text itself (replayed and recomputed) and bound to `proofs_v2_en/verify_ledgers.py` rather than parsed from Lean (Lean encodes separate route-B tables `EBDefense.bxRows`/`nineRows`/`nineGrayRows` and `SDefense.sdRows` not parsed here): Tables 8, 11, 14, 15, the lines SD1-SD6, the two B9 rules, and the shuttle reply dispatch (all 15 non-W0 replies reaching 14 distinct Black turns). Not judged: captions and column headings, the explanatory prose of Table 9 column 4 and Table 11 column 5 (pinned by SHA-256), and the conditions of Table 5 outside the 174 turns where BR3 applies. Trust boundary: restricted raw-TeX grammar (comments removed, bare CR forbidden, entire comment-stripped preamble pinned by SHA-256 alongside verbatim checks of the four macro definitions, single-tabular/single-header-row layout with whitespace-split `egin`/`\end{tabular}` forbidden, letter-only control-word boundaries with `\makeatletter` forbidden, fixed regex list of TeX/LaTeX/xparse/expl3 redefinition/hook/environment/include/hiding commands and `^^` rejected); the typeset PDF and constructs outside that grammar are not examined. Ends with 60 built-in negative controls (plus positive comment/whitespace controls). |
| `extensions/v3/{code, certificates, source_input}/` | Centre-retention cost, optimal-move, immobility locality (`certificates/local_certificate.json`, 77-node $P_I$ nonloss certificate), and full v3 reproduction scripts (five scripts: `compute_center_costs.py`, `verify_center_certificate.py`, `verify_optimal_actions.py`, `check_local_certificate.py`, `run_verification.py`). |
| `verification/paper_extensions/` | Independent third move generator and verifier for the seven structural/repetition results (`51 <= M_k <= 1,041`, `witness_mk51.json`), regression suite (`regressions.py`), Theorem 7.3 brute-force validator (`check_thm73_222.py`), and run records. |
| `verification/lean_v1_3/` | **Checker of the present Lean library** (`check.py`, `pins.json`, `agreement_deps.lean`, `v1_2_sources.zip`) and its records of 27 Dec 2026 (`records/`: `EXECUTIONS.json`, the full and core kernel replays `REPLAY.json` and `REPLAY_CORE.json` with the SHA-256 of every source and compiled file, their logs, and the clean build `CLEAN_BUILD.json`). |
| `verification/v2_library/` | v1.2 library checker and its `leanchecker` replay record for all 4,032 declarations (30 Nov 2026), kept unchanged. |
| `verification/{r_brace_gates, r_start_entries, r_start_outer, lower_human, eb_defense, s_strong, upper_human}/` | Seven route-B unit checkers of v1.2 (dependency isolation via `.thmInfo` theorem roots, positive/negative controls, pre-integration per-module `leanchecker` records from 26-29 Nov 2026), kept unchanged; `lean_v1_3` applies their rules and examples to the present files. |
| `verification/{structural_argument, structural_chapter, structural_classes, maximum_twelve}/` and nine folders with one `.py` file each | Earlier checkers whose static checks, dependency reports and examples `lean_v1_3` reuses, without their records. |
| `verification/external_crosscheck_20261023/` | October 2026 external-kernel cross-check records (`leanexport`, `con-ron`, `con-leche`, `nanoda_bin`, 55,740-transition check), executed by AI agent sessions on the author's machine. |
| `proofs/` | Earlier written proof files (79 files), included verbatim because the v1.2 unit checkers and `v2_library` verify their SHA-256 digests as fixed inputs. |
| `MANIFEST.sha256` | SHA-256 checksums for all other 469 files in this archive. |

---

## English Section Index for `proofs_v2/` (Original Korean Reply Ledgers)

Complete English tabular reply ledgers are in `proofs_v2_en/01`--`05`. For readers cross-referencing the SHA-256-pinned Korean source chapters under `proofs_v2/`:

1. `proofs_v2/R_BRACE_AND_GATES.ko.md` (607 lines; `RBaseGates.lean`, §3.2): §1 definitions & BR1; §2 blockades (BR2), BR3 (Table 5), pre-blockades (BR4, App. D.1); §3 shuttles K0-K2 & A0-A1 (Theorem 3.3); §4 seven layered gates (Tables 6 & 24, Theorem 3.4).
2. `proofs_v2/EB_DEFENSE.ko.md` (981 lines; `EBDefense.lean`, §3.3): §1 yielding states (Lemma Q, 74 moves); §2 class E row-pair & EE rules (Table 7), $K_E$ (Table 8 EL1-EL6), E-DIRECT & E-DN; §3 class B candidates, BX1-BX7 (Table 8), nine-candidate B9 rules, $Q_B$ & B-DN (Theorem 3.6).
3. `proofs_v2/S_STRONG_SOLUTION.ko.md` (866 lines; `SDefense.lean`, `StrongHuman.lean`, §§3.3-3.4): §2 SP rule check (Table 9) & `bej`/`cfg` clause; §3-§4 SQ0-SQ3, $H_L$ (SD1-SD6), $H_W$; §5 DN-S (DS1-DS10, Theorem 3.7); §6-§8 five-class assembly WL/DN/S0/Z (Table 10, Theorem 3.8); §9 strong solution & standard start reduction (Table 11, Theorems 3.9-3.10).
4. `proofs_v2/DISTANCE_LOWER.ko.md` (537 lines; `LowerHuman.lean`, §4.2): §1-§2 budget recursion (Lemma 4.5) & immune shapes (Lemma 4.6); §3-§6 50-row move table (Table 25), 14 entries, 6 floors (42 Gray replies), proving V3[4], V5[6], M1[10], M2[10], and the three roots at [11] (Theorem 4.9).
5. `proofs_v2/DISTANCE_UPPER.ko.md` (549 lines; `UpperHuman.lean`, §§4.1, 4.3): §1-§3 costs $b, q$, slow W1 (Lemma 4.2), Q8 & $Q^*$ (Lemma 4.3); §4-§7 class B, S, N, E bounds (BX1/BX5 Table 14, SD1-SD3 Table 15, NX1-NX4, EB1-EB3/QE1-QE3); §8-§9 Theorem DB-G (Table 13, Theorem 4.4) and exact maximum distance 12 (Theorem 4.10).
6. `proofs_v2/R_START_ENTRIES.ko.md` (1,158 lines; `RStartCentral.lean`, `RStartOuter.lean`): Separate branch verifying first moves from class R starts; §3.2 (SP arrival table) and §5.2 (EE arrival table) are referenced by Table 12.

---

## Quick Verification Commands

All Python scripts require Python 3.10+ (standard library only; substitute `python3` where `python` is not aliased, and `shasum -a 256 -c` on macOS if `sha256sum` is absent). Run from the archive root (all generated outputs go under `.review/`, leaving every archived file untouched):

```bash
# 1. Verify archive integrity (all 469 files other than MANIFEST.sha256)
sha256sum -c MANIFEST.sha256

# 2. Verify stored graph, rank certificates, and independent 2x2x2 / 2x2x3 solution
python -B verify.py --output .review/verification.json
python -B independent.py --no-move-policy pass --validate-222

# 3. Verify Lemma 5.3 rare-outcome-pair 271-state local certificate (standalone, read-only)
python -B verification/rare_pairs/check_proofs.py

# 4. Cross-check Tables 5, 6, 7, 9, BR4, shuttles and Appendix D against Lean, and Tables 8, 11, 14, 15, SD1-SD6, B9 and shuttle dispatch against the text and the ledger transcriptions (incl. negative controls)
python -X utf8 -B verification/appendix_d/verify_appD.py

# 5. Verify all five English tabular reply ledgers from the Section 2.1 rules and the transcribed rule tables (incl. negative controls)
python -X utf8 -B proofs_v2_en/verify_ledgers.py

# 6. Recompute from scratch and verify
python -B solve.py --output .review/recomputed
python -B verify.py --data-dir .review/recomputed --output .review/recomputed.json

# 7. Verify Section 5.5-5.6 centre costs, optimal moves, and v3 extension checks (5 scripts)
python -X utf8 -B extensions/v3/code/compute_center_costs.py --output .review/v3_costs.json
python -X utf8 -B extensions/v3/code/verify_center_certificate.py
python -X utf8 -B extensions/v3/code/verify_optimal_actions.py
python -X utf8 -B extensions/v3/code/check_local_certificate.py --output .review/v3_local_check.json
python -X utf8 -B extensions/v3/code/run_verification.py --output .review/v3_run

# 8. Recompute Section 5 & Section 7 results (incl. 51 <= M_k <= 1,041; ~2 min) + Thm 7.3 brute-force check
python -X utf8 -B verification/paper_extensions/check.py --output .review/paper_ext
python -X utf8 -B verification/paper_extensions/regressions.py --output .review/paper_ext_reg
python -X utf8 -B verification/paper_extensions/check_thm73_222.py

# 9. Static check of the Lean library against v1.2 (no Lean needed; ~15 s)
python -X utf8 -B verification/lean_v1_3/check.py --static-only --output .review/lean_static
```

Note on Step 8: the frozen verifier `verification/paper_extensions/check.py` retains the earlier draft numbering `Theorem 8.2` in its JSON output for what is Theorem 7.3 in the current manuscript; the mathematical statement and numerical outputs are identical.

Scope of Step 9: every `.lean` file is compared with the SHA-256 pinned in `pins.json`; the 98 files that did not change are those of the v1.2 replay record; the other 33 are compared with v1.2 declaration by declaration. This is a comparison of texts. That the present proofs are correct is established by Lean, below.

For the full Lean 4 verification (requires `leanprover/lean4:v4.35.0`; 16 GB of memory recommended), from the archive root:

```bash
cd formal
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
python -B run_leanchecker.py --target full
cd ..
python -X utf8 -B verification/lean_v1_3/check.py --output .review/lean
```

The last command repeats the static check and adds the build, the axiom audit, the dependency reports and the 262 examples (about 20-25 minutes with a finished build). It ends with `PASS_WITHOUT_REPLAY`, because the replay was run separately; `--replay full` includes it. `--target core` replays only route B with its imports (53 modules, 16 minutes). No replay uses `--fresh`: the compiled files of Lean's own library are trusted as installed.

---

## Key Artifact SHA-256 Digests

- `results/full_graph.json.gz`: `fc62596760971b36d49131d516ab3bc53fa43ff43b44cc9d312aefb923dbea5e`
- `results/certificate.json.gz`: `5100b1d7aacd18cadabc88485f4777d539f2cc065a25c39bae2904772bf59c09`
- `verification/paper_extensions/witness_mk51.json`: `aa6354f22901e191ed45194b2231f713f9e0e06da36617cd2d45e191c5669cc6`
- `verification/rare_pairs/local_certificate.json`: `873a4cb66711857f5eb236f72693f235526b1affe606918872c291cb657b2a66`

---

## AI Provenance & Licensing

AI systems performed most of the mathematical exploration, proof construction, programming, Lean formalization, review, and manuscript writing under the direction of Sangseok Lee, who takes full responsibility for the entire content (see Section 8.4 of the manuscript). None of the AI systems is an author.

- **Manuscript, proofs, datasets, certificates, and records:** Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Source code (`.py`, `.lean`):** MIT License.
- See `LICENSE` for full terms.
