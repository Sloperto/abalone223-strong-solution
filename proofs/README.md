# Complete written proof of 2×2×3 Abalone

**English** | [한국어](README.ko.md) | [Repository](../README.md)

This is the integrated, corrected version of the finite-case proof, dated **11 October 2026**. The mathematical chapters and worksheets are in Korean; the notation, coordinates, and moves are specified in the documents. Start with the [complete theorem and strategy guide](COMPLETE_SOLUTION.md).

The proof covers **all 8,400 pre-ejection states**, supplies an outcome-preserving strategy for each, and handles compulsory pass, immediate loss, and immediate draw at immobile states. Under compulsory passing the counts are **W 4,880 / D 1,820 / L 1,700**. The separate [distance proof](EXACT_DISTANCE.md) establishes exact optimal termination distances under that rule, with maximum **12 plies**. Exact distances for the other two conventions are not claimed by these worksheets.

“Hand-checkable” means that the proof can be checked from the rules, written case tables, decreasing-rank arguments, and nonlosing strategies, without executing software or trusting an external tablebase. It is an extensive finite case analysis: the distance component alone has 1,080 symmetry representatives and 3,225 explicitly listed moves for 523 non-immediate decisive representatives. Discovery, authoring, and cross-checking used computers.

## AI use and provenance

Sangseok Lee chose the topic, goal, and direction. **ChatGPT GPT-6 Pro** and **Codex GPT-6 Astra** performed most of the proof construction, code development, review, and writing. This disclosure does not claim that every argument was personally derived or checked by the human project initiator. AI-generated arguments and code are part of this project. Separate implementations provide cross-checks; this is not external peer review or proof-assistant certification.

For a review checklist beyond the numbered headings, see the [proof-obligation register](../docs/PROOF_OBLIGATIONS.md). It includes the central-entry supplement and V/U arguments, and disambiguates document-local tactic names. It is an index, not another certificate.

## Reading order

**Shared gate geometry (17 October 2026):** [EX4 and DP](R_GATE_COMMON_PRINCIPLES.md) factor the repeated T/CA exits and W/CH diagonal escapes into two local lemmas. Both diagonal source shapes reach the same two Black shapes. The unsafe cfj and safe-but-nonprogressing cgj boundaries remain distinct. [Checks and unchanged-policy comparison](../verification/r_gate_common/README.ko.md).

**Direct OE entry (17 October 2026):** [DS, DG and DO](R_OUTER_DIRECT_ENTRY.md) derive entry from source occupancy, without the old J guards, six IC rows or two transfer replacements. Two simultaneous single-fill obstructions, decomposition of cross-group moves and anchored outer strokes supply the witnesses. The earlier OE/J route is preserved. [Construction and checks](../verification/r_outer_direct/README.ko.md).

**Read the current R proof in one route:** [foundations through the full solution](R_INTEGRATION.md) →
[strategy memory and actual symmetry frames](R_OUTER_HANDOFF.md#7-문과-대칭틀을-기억하는-전략) →
[a complete seven-ply example](R_OUTER_HANDOFF.md#8-실제로-7-ply를-쓰는-한-경로).
The milestone summaries below retain the development history and alternative proofs.

**Finite handoff for the whole R domain (17 October 2026):** [three outer gates and R-HANDOFF](R_OUTER_HANDOFF.md) connect OE/EE 612 sources to the common bases. With 432 central and 740 W1 sources, all 1,784 R sources have a common geometric seven-ply handoff bound. CA/CH/CJ strictly descend into established F/N/base strategies. Positive RG/RC closure conclusions are not premises; their local negative preimages and OE/EE source arguments remain. [Reproduction and scope](../verification/r_outer_handoff/README.ko.md).

**Central route unified (17 October 2026):** the reviewer-proposed [SF-SP bridge and CENTRAL-HANDOFF](R_SPLIT_PROGRESS.md#5-sf-sp-빈-상대-중앙의-32출발을-같은-기초로-연결한다) give the disjoint partition 210 SB + 32 SF-SP + 190 SP = 432, with a common seven-ply handoff bound. The same SF moves now reach ST/PK4/F/N directly. The outer OE/EE 612 sources left at that milestone are now covered by R-HANDOFF above. [New validation and coordinate schema](../verification/r_split_review_20261017/README.ko.md).

**Unsupported split-center compression completed (17 October 2026): [progress theorem SP](R_SPLIT_PROGRESS.md).**
All previously remaining 190 sources / 49 orbits use four end exits (104 sources) or rearrangement (86).
Caged opposing end marbles and two diagonal pivots give seven reusable gates with strictly decreasing heights.
Within four Black choices / seven plies, play reaches an earlier nonloss or winning strategy, not necessarily termination.
Together with SB/SF this completes the additional route for all 432 critical one-Black-center R sources.
SP reuses local exclusion arguments, but not the positive RS/RG/RC nonloss conclusions.
Nine Black shape classes and eight coarse obstruction rows remain. The former full-R eight-ply computed observation is a different construction from the new seven-ply handoff theorem above.
[Construction, checks and evidence](../verification/r_split_progress/README.ko.md).

**Central-brace and shuttle compression (17 October 2026): [SB, SF, SG, ST and AK](R_BRACE_AND_SHUTTLE.md).**
A brace makes Black's shape rigid under opposing moves. Three losing pinches then give nonloss for 866 sources;
target closure reduces to their one-move predecessors. The new common route covers 242 of RS's 432 critical sources.
That milestone left 190 unsupported split-center sources / 49 representatives for compression; SP above now handles them.
A forced shuttle explains why all repetition cannot simply be replaced by finite entry into the stable shape bases.
AK-D also gives both players nonloss strategies and proves a draw in its 20 symmetric states.
Entry of all R sources within four rounds is a separate **computed certificate**, not a new geometric bound.
[Reproduction, scope and evidence](../verification/r_brace_compression/README.ko.md). Original proofs are preserved.

**All outer sources compressed (17 October 2026): [EE, EN and corollary ER](R_EMPTY_CENTER_ENTRY.md).**
EE constructs entry for 268 non-W1 empty-center sources: 260 single-marble and eight group entries.
EN adds a genuinely closed target outside the old sufficient J guard, using all four Gray replies.
Together with OE's 344 sources, ER covers all 612 critical outer sources without the old 17-shape source split.
RS and RG/RC remain premises. For the subsequent partial compression of RS's 432 sources, see SB/SF above.
[Construction and checks](../verification/r_empty_center_entry/README.ko.md).

**Entry compression by paired obstructions (17 October 2026): [IC, OC and theorem OE](R_ENTRY_COLLISIONS.md).**
Six intersections of rejected sufficient entry guards handle all 344 outer-Black sources with one Gray center.
Central entry closes after every reply in 336 states; eight states require an outer move.
Failure of a sufficient J guard does not generally mean danger. RG/RC and the old 33-shape strategy are preserved.
[Checks](../verification/r_entry_collisions/README.ko.md). The 268 empty-center sources left at that milestone are covered by EE above.

**Common geometric principles for R (17 October 2026): [CP1–CP5 and theorem CE](R_COMMON_PRINCIPLES.md).**
The key is whether a threatened opponent marble can fill the missing center while escaping the threat.
CE proves a safe central reply for every outer R source without the 17-shape split.
Closure after every opponent reply still needs the existing RG/RC conditions. [Checks](../verification/r_common_principles/README.ko.md).

**Current R reading and integration route:** [dependency DAG and corollary R-I](R_INTEGRATION.md),
[obligations for all 33 source shapes](R_SHAPE_OBLIGATIONS.md). The integration guide connects R-HANDOFF and the preserved R-G proof separately to lemma R, local certification and DZ′. The 33-shape map belongs to the earlier R-G route.

**Complete geometric proof of R (17 October 2026): [R-G](R_GEOMETRIC_PROOF.md).**
The [RS](R_SOURCE_CENTRAL.md) one-center cases and [RE](R_SOURCE_EMPTY.md) empty-center cases construct entry moves
for all 16+17 source shapes, then use RG/RC closure and nonloss iteration.
**Representative-wise entry existence and the old RI response certificate are not premises.**
This is a geometric finite case proof, not proof-assistant certification or a claim of new external review.
[Complete checks](../verification/r_geometric_complete/README.ko.md), [completion audit](../docs/R_GEOMETRIC_COMPLETION_AUDIT.ko.md).

**Earlier milestone toward full R geometry (17 October 2026):** [One-center source theorem RS](R_SOURCE_CENTRAL.md)
constructs entry moves from occupancy for all 16 one-center shapes (432 states / 112 representatives).
Together with the existing adh lemma, the remaining general entry proof concerns 588 empty-center states / 153 representatives.
The goal was active at this milestone; R-G above completes the remaining empty-center sources. [Checks and records](../verification/r_source_central/README.ko.md). RC below supplies destination closure.

**Geometric closure route for R:** [Geometric closure RC1–RC7](R_GEOMETRIC_CLOSURE.md) handles 265 representatives
through eleven destination shapes and the remaining eight through two checkpoint principles, **without reading the old RI response certificate**.
At the RC stage, source-side entry had a geometric proof for 13 representatives / 44 states; 260 representatives / 1,000 states still relied on finite checking. RS above extends this source coverage.
See [checks and records](../verification/r_geometric_closure/README.ko.md). This is not a fully geometric completeness proof or formal verification of prose.

**Earlier geometric step for R:** [Six entry lemmas RG1–RG5](R_GEOMETRIC_ENTRY.md) use three-marble
occupancy constraints to prove closure for six destination shapes. They handle 218 representatives;
the [55 residual representatives](r_invariant/GEOMETRIC_RESIDUAL.md) retain 331 replies from the original
certificate. Completeness of the entry/residual partition still uses finite checking.
[Checks and records](../verification/r_geometric_entry/README.ko.md). The direct R invariant below is the preserved earlier route.

**New alternative for Lemma R (2026-10-16):** [A direct nonloss invariant](LEMMA_R_INVARIANT.md)
proves R without the existing outcome lists. It uses three bridge types leading to two supported-center
positions, plus six tactical rows for the losing exceptions. Closure still relies on a
[273-representative certificate](r_invariant/RETURN_CERTIFICATE.md); a short general geometric
derivation remains open. This is further compression research, not a gap in the complete solution below.
See the [dedicated checks and scope](../verification/lemma_r_invariant/README.ko.md).

**Compressed route (recommended entry, 15 October 2026):** [the solution through three principles](COMPRESSED_SOLUTION.md) (Korean).
Center ownership, unavoidable threats and repeating defense reduce the whole W/D/L proof to the 36 rows of
[TB1](THREAT_BOUNDARY.md) and the 89 stay moves of the [draw closure DZ](DRAW_CLOSURE.md). The [distance-12 upper bound DB](DISTANCE_BOUND.md) proves 12 = 4 + 8 = 6 + 6 with 27 rows, and the [lower bound DL](DISTANCE_LOWER.md) shows with 15 rows that 12 is needed (maximum exactly 12). The [threat geometry](THREAT_GEOMETRY.md) chapter explains these tables by five threats and three defenses, and [answer geometry](THREAT_ANSWERS.md) decides distance-1/2 losses by the three failure modes of simultaneous answers; the [stay rule](STAY_RULE.md) explains drawing moves by four conditions (their existence rests on DZ or a computational certificate). The chapters below are the original route and regional explanations.

**Shape proof of all of P:** [straddle-shape theorem PF1–PF5](DEFENDER_SHAPES.md) (Korean).
If Black holds d,f or e,g and the third marble is not on that pair's outer corner, Black never loses
except to an immediate ejection with Gray to move (800 states). One four-ply shuttle and 27 entries
then give Black nonloss for all 65 P types / 254 states without PC/PS or the old P table.
[Local checks](../verification/defender_shapes/README.ko.md).
The [shape-nonloss classification PK1–PK5](DEFENDER_SHAPE_CLASSIFICATION.md) (Korean) adds the end-pair shape `bde`
and proves that exactly 7 symmetry classes / 22 Black placements determine Black nonloss by shape alone.
[Classification checks](../verification/defender_shape_classification/README.ko.md).

**Win/loss skeleton:** [threat-boundary theorem TB1](THREAT_BOUNDARY.md) (Korean). Every won or lost state reaches the
ejection/center boundary within 6 plies. The 70 F types take 21 winning moves, 6 residual replies and one
"every move concedes" test; the B win/loss exceptions take 7 rows; no completed B or draw result is used.
[TB checks](../verification/threat_boundary/README.ko.md).

**First P defense kernel:** [Five checkpoints and eight return rows](DEFENDER_CORE.md).
Two geometric guards and two preceding tactics establish Black nonloss for 14 P types / 54 states,
including short entries. [Local validation](../verification/defender_core/README.ko.md).
The [four-ply shuttle PS1–PS4](DEFENDER_SHUTTLE.md) adds five types / 20 states with fixed ae and d anchors.
Together the two chapters cover 19 P types / 74 states; the shape proof above covers all of P.
[Shuttle validation](../verification/defender_shuttle/README.ko.md).

**Finite nonloss reduction for Q:** [All 63 types reduce to preceding strategies](SPLIT_DRAW_FINITE_REDUCTION.md).
Ranks 0–7 certify 126 obligations for a fixed protected player. They bound the
handoff to prior strategies, not termination or the length of a drawn game.
[New validation record](../verification/q_finite_reduction/README.ko.md).

**Compressed S tactics:** [Central pushes and ejection threats for all 70 F types](SPLIT_TACTICS_COMPRESSED.md).
The original definitions and decreasing stages remain, while geometric lemmas
replace repeated responses. Check 21 winning choices, 24 surviving replies, and
one B reply; completeness of the surviving moves for 13 representatives remains
an obligation. [New validation record](../verification/split_tactics_compression/README.ko.md).

**New compressed route (14 October 2026):** [There is no need to wait with an empty center](EMPTY_CENTER_ONE_STEP.md).
An outcome-optimal first move can always eject immediately or enter the center.
This replaces the E-internal 51-type, five-stage induction while retaining the
established A/B/S/N boundaries. See the [separate checks and scope](../verification/empty_center_compression/README.ko.md).

| Document | Role |
|---|---|
| [Complete solution](COMPLETE_SOLUTION.md) | Theorem 35, the five exhaustive classes, and strategy lookup |
| [Basic proofs](PROOFS.md) | Rules, ejections, central occupation, sixteen exceptions, and the LL example |
| [Common foundations](PROOF_FOUNDATIONS.md) | Complete move enumeration, symmetries, finite strategy composition, and nonloss invariants |
| [Anchor region](ANCHOR_REGION.md) | K and J draw regions with every exit treated |
| [Defender tactics](DEFENDER_TACTICS.md) | Finite tactics needed to justify the P region's exits |
| [Defender region](DEFENDER_REGION.md) | A fixed player's nonloss proof, then separate application to both players |
| [Center reduction](CENTER_REDUCTION.md) | Exhaustive classes A, B, S, N, E and all four immobile states |
| [Split-center tactics](SPLIT_TACTICS.md) | Finite W/L cases with strictly decreasing proof stages |
| [Compressed split-center tactics](SPLIT_TACTICS_COMPRESSED.md) | An alternative proof of the same 70 F types using shared geometry and residual cases |
| [Split-center draws and coverage](SPLIT_DRAW_REGION.md) | Both players' nonloss strategies and all 216 representatives |
| [Finite reduction for Q](SPLIT_DRAW_FINITE_REDUCTION.md) | An alternative nonloss proof using earlier boundaries and decreasing ranks for both player roles |
| [Nonowner's turn](NONOWNER_SOLUTION.md) | One-move reduction to already solved classes |
| [Empty center](EMPTY_CENTER_SOLUTION.md) | All 146 representatives and finite reduction to the solved boundary |
| [Immobility conventions](NO_MOVE_RULES.md) | Only the four immobile states change value under immediate draw |
| [Exact distance](EXACT_DISTANCE.md) | Upper and lower bounds, maximum 12, and a separate six-ply LL proof |
| [All-state distance index](distance_proof/COVERAGE.md) | 1,080 representatives and links by number to the distance worksheets |

The W/D/L proof is established before the distance result. Neither local W/L consistency nor the existence of a cycle alone establishes the claimed outcome. Finite wins use terminating strategies; draws require a nonlosing strategy for each player.

## Integrated v3 refinements

Read the [integration guide](../docs/MATHEMATICAL_INTEGRATION.ko.md) after the original chapters. Central quantitative bounds and the two-ply center-preservation cost follow PROOFS Theorem 4; value/distance/all-optimal-action locality follows NO_MOVE_RULES; fresh-history and accumulated-history results follow EXACT_DISTANCE. The original A/B/S/N/E proof and all distance worksheets remain in place.

The [v3 central compilation](../extensions/v3/CENTRAL_CONTROL_COMPLETE.ko.md) reproduces the central chapter, cost argument, and detailed appendices for continuous reading. It is not an additional independent proof. Its v2 label identifies the inherited central component within v3. [Fresh integration checks](../verification/v3_full_20261014/README.ko.md) are separate from the unchanged historical logs.

## Integration correction and optional checking

Integration review found a shared renderer/checker defect: a legal translation such as `ab→bc` was sometimes labeled as an ejection even when no opposing marble occupied c. **278 W1 witness occurrences were corrected**, including 63 in the coverage index and 215 in distance move tables. For example, `abe/dfh;B` wins immediately by `be⇒h`, not `ab⇒c`. The positions, W/D/L labels, distances, and optimal move choices did not change.

A separate parser checked the corrected certificate with the repository's original bitboard move generator. It verifies the indicated victim and actual ejection, every listed action, symmetry references, both distance inequalities, coverage, and all draw successors. It first validates the certificate, then compares all 8,400 distances and 25,200 W/D/L entries across the three conventions with the existing results. The strengthened earlier auditors also passed and rejected deliberately reintroduced false ejection evidence.

The executable checker parses only `distance_proof/COVERAGE.md` and `DISTANCE_*.md`, using the shared `solve.Board` move generator. It checks the structured certificate, including all-state draw conditions; other Markdown files are hashed but not parsed. Natural-language arguments and the separate tactical tables in the other chapters remain separate review targets. The JSON report explicitly records this scope and `prose_semantically_checked: false`. A recorded document hash identifies input bytes, not a verified argument.

From the repository root, an optional reproducible check is:

```bash
python3 verify_written_proof.py
```

The checker requires only Python 3.10+ and the files already in this repository. Its success is supporting error detection, not a premise replacing the written proof. Original drafts, exploration tools, and detailed review records are preserved in a separate local archive outside the repository; no mathematical reference in this final proof depends on that archive.
