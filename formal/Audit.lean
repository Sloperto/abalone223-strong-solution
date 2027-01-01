import AbstractGame
import Abalone

-- Public statement types expose all game/certificate hypotheses.
#check @AbstractGame.nl_nonloss
#check @AbstractGame.fr_handoff_by_rank
#check @AbstractGame.fr_exists_target_entry
#check @AbstractGame.fr_exists_winWithin
#check @AbstractGame.fr_finiteWin

-- Actual transitive axiom dependencies, not a source-text claim.
#print axioms AbstractGame.Player.eq_of_ne_other
#print axioms AbstractGame.Strategy.has_move
#print axioms AbstractGame.Strategy.prefix_or_terminal
#print axioms AbstractGame.SafeFrom.terminal_winner
#print axioms AbstractGame.WinWithin.no_infinite
#print axioms AbstractGame.WinWithin.exists_win
#print axioms AbstractGame.handoff_reachable
#print axioms AbstractGame.handoff_entry
#print axioms AbstractGame.nl_nonloss
#print axioms AbstractGame.RankConditions.ranked
#print axioms AbstractGame.handoff_budget
#print axioms AbstractGame.fr_handoff_by_rank
#print axioms AbstractGame.fr_exists_target_entry
#print axioms AbstractGame.fr_winWithin
#print axioms AbstractGame.fr_exists_winWithin
#print axioms AbstractGame.fr_winFrom
#print axioms AbstractGame.fr_finiteWin
#print axioms AbstractGame.Examples.cycle_nonloss
#print axioms AbstractGame.Examples.cycle_not_finiteWin
#print axioms AbstractGame.Examples.cycle_not_winWithin
#print axioms AbstractGame.Examples.escape_not_nonloss
#print axioms AbstractGame.Examples.escape_exists_safe_reply
#print axioms AbstractGame.Examples.losing_terminal_not_nonloss
#print axioms AbstractGame.Examples.descent_winWithin

-- Auxiliary state is implemented as deterministic memory on the original game.
#check @AbstractGame.MemoryExtension.reach_iff
#check @AbstractGame.MemoryExtension.winFrom_lower_iff
#check @AbstractGame.MemoryExtension.fr_exists_winWithin_lower
#print axioms AbstractGame.MemoryExtension.move_lift_unique
#print axioms AbstractGame.MemoryExtension.reach_project
#print axioms AbstractGame.MemoryExtension.reach_lift
#print axioms AbstractGame.MemoryExtension.reach_iff
#print axioms AbstractGame.MemoryExtension.infinitePlay_lower_iff
#print axioms AbstractGame.MemoryExtension.safeFrom_lower_iff
#print axioms AbstractGame.MemoryExtension.winWithin_lower_iff
#print axioms AbstractGame.MemoryExtension.winFrom_lower_iff
#print axioms AbstractGame.MemoryExtension.nonloss_lower
#print axioms AbstractGame.MemoryExtension.finiteWin_lower
#print axioms AbstractGame.MemoryExtension.exists_winWithin_lower
#print axioms AbstractGame.MemoryExtension.nl_nonloss_lower
#print axioms AbstractGame.MemoryExtension.fr_finiteWin_lower
#print axioms AbstractGame.MemoryExtension.fr_exists_winWithin_lower
#print axioms AbstractGame.MemoryExamples.remembered_same_board_different_choice
#print axioms AbstractGame.MemoryExamples.no_stationary_choice_matches_these_prefixes
#print axioms AbstractGame.MemoryExamples.initial_aux_is_fixed
#print axioms AbstractGame.MemoryExamples.both_escape_replies_lift
#print axioms AbstractGame.MemoryExamples.arbitrary_aux_target_rejected
#print axioms AbstractGame.MemoryExamples.escape_terminal_has_no_move
#print axioms AbstractGame.MemoryExamples.sound_moves_alone_do_not_transfer_nonloss

-- Concrete R coordinates and the remembered-frame controller; Game remains an input.
#check @Abalone.RMemory.boardStrategy
#check @Abalone.RMemory.initialized_reach_iff
#check @Abalone.RMemory.initialized_fr_winWithin
#print axioms Abalone.frameCell_involution
#print axioms Abalone.frameCell_compose
#print axioms Abalone.frameCell_coord
#print axioms Abalone.CellSet.decode_encode
#print axioms Abalone.CellSet.encode_injective
#print axioms Abalone.transform_compose
#print axioms Abalone.Board.ofMasks_encode
#print axioms Abalone.Board.normalize_turn
#print axioms Abalone.RMemory.handed_lock
#print axioms Abalone.RMemory.gray_preserves_ref
#print axioms Abalone.RMemory.gray_winning_handoff
#print axioms Abalone.RMemory.black_reclassifies_actual
#print axioms Abalone.RMemory.pending_reclassifies_actual
#print axioms Abalone.RMemory.gate_height_le_three
#print axioms Abalone.RMemory.makeRef_actual_frame
#print axioms Abalone.RMemory.extension_update
#print axioms Abalone.RMemory.boardStrategy_initial
#print axioms Abalone.RMemory.boardStrategy_update
#print axioms Abalone.RMemory.initialized_reach_iff
#print axioms Abalone.RMemory.initialized_infinite_iff
#print axioms Abalone.RMemory.initialized_winWithin_iff
#print axioms Abalone.RMemory.initialized_winFrom_iff
#print axioms Abalone.RMemory.initialized_nonloss
#print axioms Abalone.RMemory.gray_reply_lifts_remembered
#print axioms Abalone.RMemory.gray_reply_lifts_winning_handoff
#print axioms Abalone.RMemory.initialized_nl_nonloss
#print axioms Abalone.RMemory.initialized_fr_finiteWin
#print axioms Abalone.RMemory.initialized_fr_winWithin
#print axioms Abalone.RMemoryExamples.initial_pending
#print axioms Abalone.RMemoryExamples.first_gate_CJ_I
#print axioms Abalone.RMemoryExamples.second_gate_N_R
#print axioms Abalone.RMemoryExamples.third_gate_T_H
#print axioms Abalone.RMemoryExamples.final_base
#print axioms Abalone.RMemoryExamples.final_handoff_stays_fixed
#print axioms Abalone.RMemoryExamples.normalized_ref_gives_wrong_action
#print axioms Abalone.RMemoryExamples.actual_ref_gives_present_origin
#print axioms Abalone.RMemoryExamples.recomputing_gate_loses_reference
#print axioms Abalone.RMemoryExamples.old_reference_still_supplies_action

-- Actual first-ejection/pass game on well-formed positions, with no Game parameter.
#check Abalone.Rules.game
#check @Abalone.RGame.boardStrategy
#check @Abalone.RGame.nl_nonloss
#print axioms Abalone.Rules.game
#print axioms Abalone.Rules.live_board_no_winner
#print axioms Abalone.Rules.live_of_no_winner
#print axioms Abalone.Rules.raw_turn
#print axioms Abalone.Rules.physical_turn
#print axioms Abalone.Rules.move_turn
#print axioms Abalone.Rules.terminal_winner_other_turn
#print axioms Abalone.Rules.ejection_winner_is_mover
#print axioms Abalone.Rules.game_turn
#print axioms Abalone.Rules.game_winner
#print axioms Abalone.Rules.terminal_has_no_move
#print axioms Abalone.Rules.forced_pass
#print axioms Abalone.Rules.no_added_pass
#print axioms Abalone.Rules.winner_first
#print axioms Abalone.Rules.winner_second
#print axioms Abalone.RGame.extension
#print axioms Abalone.RGame.initial_memory_fixed
#print axioms Abalone.RGame.observed_update
#print axioms Abalone.RGame.reach_iff
#print axioms Abalone.RGame.infinite_play_iff
#print axioms Abalone.RGame.winWithin_iff
#print axioms Abalone.RGame.winFrom_iff
#print axioms Abalone.RGame.gray_reply_lifts
#print axioms Abalone.RGame.nonloss
#print axioms Abalone.RGame.nl_nonloss
#print axioms Abalone.RGame.fr_finiteWin
#print axioms Abalone.RGame.fr_winWithin
#print axioms Abalone.RulesExamples.published_seven_moves_legal
#print axioms Abalone.RulesExamples.handoff_is_not_game_termination
#print axioms Abalone.RulesExamples.actual_ejection_legal
#print axioms Abalone.RulesExamples.actual_ejection_wins
#print axioms Abalone.RulesExamples.legal_slide_does_not_eject
#print axioms Abalone.RulesExamples.blocked_not_an_immediate_loss
#print axioms Abalone.RulesExamples.blocked_has_no_geometric_move
#print axioms Abalone.RulesExamples.blocked_has_forced_pass
#print axioms Abalone.RulesExamples.triangle_group_is_not_a_legal_move
#print axioms Abalone.RulesExamples.overlapping_board_rejected
#print axioms Abalone.RulesExamples.wrong_terminal_turn_rejected
#print axioms Abalone.RulesExamples.concrete_R_initial_memory

-- Raw move preservation and exact, order/multiplicity-preserving lifting.
#check @Abalone.Rules.raw_target_valid
#check @Abalone.Rules.physical_values
#print axioms Abalone.Rules.applySegment_first_preserves
#print axioms Abalone.Rules.applySegment_second_as_first
#print axioms Abalone.Rules.applySegment_preserves_valid
#print axioms Abalone.Rules.raw_target_valid
#print axioms Abalone.Rules.physical_values
#print axioms Abalone.Rules.physical_mem_iff
#print axioms Abalone.Rules.raw_never_dropped
#print axioms Abalone.Rules.physical_length
#print axioms Abalone.Rules.physical_empty_iff
#print axioms Abalone.Rules.forced_pass_raw

-- Independent relational specification, primitive bridges, and both directions.
#check @Abalone.MoveSpec.LegalMove
#check @Abalone.RuleEquivalence.raw_iff_spec
#check @Abalone.RuleEquivalence.game_move_iff
#print axioms Abalone.RuleEquivalence.all_cells
#print axioms Abalone.RuleEquivalence.coord_injective
#print axioms Abalone.RuleEquivalence.neighbor_some_iff
#print axioms Abalone.RuleEquivalence.neighbor_none_iff
#print axioms Abalone.RuleEquivalence.advance_iff
#print axioms Abalone.RuleEquivalence.unit_iff
#print axioms Abalone.RuleEquivalence.axis_iff
#print axioms Abalone.RuleEquivalence.formation_length
#print axioms Abalone.RuleEquivalence.formation_iff
#print axioms Abalone.RuleEquivalence.translate_sound
#print axioms Abalone.RuleEquivalence.translate_complete
#print axioms Abalone.RuleEquivalence.translate_iff
#print axioms Abalone.RuleEquivalence.transport_sound
#print axioms Abalone.RuleEquivalence.transport_complete
#print axioms Abalone.RuleEquivalence.transport_iff
#print axioms Abalone.RuleEquivalence.moving_eq
#print axioms Abalone.RuleEquivalence.opposing_eq
#print axioms Abalone.RuleEquivalence.live_iff
#print axioms Abalone.RuleEquivalence.entries_eq
#print axioms Abalone.RuleEquivalence.allOwn_iff
#print axioms Abalone.RuleEquivalence.vacant_iff
#print axioms Abalone.RuleEquivalence.endpointFree_iff
#print axioms Abalone.RuleEquivalence.rearrange_iff
#print axioms Abalone.RuleEquivalence.scan_iff
#print axioms Abalone.RuleEquivalence.run_nonempty_contact
#print axioms Abalone.RuleEquivalence.action_sound
#print axioms Abalone.RuleEquivalence.action_complete
#print axioms Abalone.RuleEquivalence.action_iff
#print axioms Abalone.RuleEquivalence.application_iff
#print axioms Abalone.RuleEquivalence.raw_sound
#print axioms Abalone.RuleEquivalence.raw_complete
#print axioms Abalone.RuleEquivalence.raw_iff_spec
#print axioms Abalone.RuleEquivalence.legal_preserves_valid
#print axioms Abalone.RuleEquivalence.physical_iff_spec
#print axioms Abalone.RuleEquivalence.raw_empty_iff_no_legal
#print axioms Abalone.RuleEquivalence.source_live_iff
#print axioms Abalone.RuleEquivalence.game_move_iff
#print axioms Abalone.MoveSpecExamples.direct_slide
#print axioms Abalone.MoveSpecExamples.direct_ejection
#print axioms Abalone.MoveSpecExamples.direct_interior_push
#print axioms Abalone.MoveSpecExamples.triangle_not_formation

-- HO phase ranks, actual first entry, and transfer through fixed memory.
#check @AbstractGame.phaseRank_own
#print axioms AbstractGame.phaseRank_own
#check @AbstractGame.phaseRank_opponent
#print axioms AbstractGame.phaseRank_opponent
#check @AbstractGame.phaseRank_positive
#print axioms AbstractGame.phaseRank_positive
#check @AbstractGame.HandoffOrderConditions.rankConditions
#print axioms AbstractGame.HandoffOrderConditions.rankConditions
#check @AbstractGame.ho_handoff_by_rank
#print axioms AbstractGame.ho_handoff_by_rank
#check @AbstractGame.ho_exists_target_entry
#print axioms AbstractGame.ho_exists_target_entry
#check @AbstractGame.ho_base_entry
#print axioms AbstractGame.ho_base_entry
#check @AbstractGame.ho_zero_entry
#print axioms AbstractGame.ho_zero_entry
#check @AbstractGame.ho_nonloss
#print axioms AbstractGame.ho_nonloss
#check @AbstractGame.ho_finiteWin
#print axioms AbstractGame.ho_finiteWin
#check @AbstractGame.ho_exists_winWithin
#print axioms AbstractGame.ho_exists_winWithin
#check @AbstractGame.entryRank_initial
#print axioms AbstractGame.entryRank_initial
#check @AbstractGame.HandoffOrderConditions.withEntry
#print axioms AbstractGame.HandoffOrderConditions.withEntry
#check @AbstractGame.ho_withEntry_target_entry
#print axioms AbstractGame.ho_withEntry_target_entry
#check @AbstractGame.MemoryExtension.ho_nonloss_lower
#print axioms AbstractGame.MemoryExtension.ho_nonloss_lower
#check @AbstractGame.MemoryExtension.ho_finiteWin_lower
#print axioms AbstractGame.MemoryExtension.ho_finiteWin_lower
#check @AbstractGame.MemoryExtension.ho_exists_winWithin_lower
#print axioms AbstractGame.MemoryExtension.ho_exists_winWithin_lower
#check @AbstractGame.HandoffOrderExamples.phases
#print axioms AbstractGame.HandoffOrderExamples.phases
#check @AbstractGame.HandoffOrderExamples.conditions
#print axioms AbstractGame.HandoffOrderExamples.conditions
#check @AbstractGame.HandoffOrderExamples.entry
#print axioms AbstractGame.HandoffOrderExamples.entry
#check @AbstractGame.HandoffOrderExamples.arrival_seven
#print axioms AbstractGame.HandoffOrderExamples.arrival_seven
#check @AbstractGame.HandoffOrderExamples.reach_state
#print axioms AbstractGame.HandoffOrderExamples.reach_state
#check @AbstractGame.HandoffOrderExamples.arrival_exactly_seven
#print axioms AbstractGame.HandoffOrderExamples.arrival_exactly_seven
#check @AbstractGame.HandoffOrderExamples.already_base
#print axioms AbstractGame.HandoffOrderExamples.already_base
#check @AbstractGame.HandoffOrderExamples.zero_base
#print axioms AbstractGame.HandoffOrderExamples.zero_base
#check @AbstractGame.HandoffOrderExamples.nonloss_seven
#print axioms AbstractGame.HandoffOrderExamples.nonloss_seven
#check @AbstractGame.HandoffOrderExamples.arrival_is_not_termination
#print axioms AbstractGame.HandoffOrderExamples.arrival_is_not_termination

-- The actual height-one X gate: all Gray replies, named response and HO/FR.
#check @Abalone.RX.gray_all
#print axioms Abalone.RX.gray_all
#check @Abalone.RX.gray_counts
#print axioms Abalone.RX.gray_counts
#check @Abalone.RX.gray_live
#print axioms Abalone.RX.gray_live
#check @Abalone.RX.gray_cases
#print axioms Abalone.RX.gray_cases
#check @Abalone.RX.gray_spec_cases
#print axioms Abalone.RX.gray_spec_cases
#check @Abalone.RX.source_live
#print axioms Abalone.RX.source_live
#check @Abalone.RX.reply_live
#print axioms Abalone.RX.reply_live
#check @Abalone.RX.source_turn
#print axioms Abalone.RX.source_turn
#check @Abalone.RX.reply_turn
#print axioms Abalone.RX.reply_turn
#check @Abalone.RX.target_turn
#print axioms Abalone.RX.target_turn
#check @Abalone.RX.height_one
#print axioms Abalone.RX.height_one
#check @Abalone.RX.ref_keeps_canonical_frame
#print axioms Abalone.RX.ref_keeps_canonical_frame
#check @Abalone.RX.named_gray_legal
#print axioms Abalone.RX.named_gray_legal
#check @Abalone.RX.reply_no_W0
#print axioms Abalone.RX.reply_no_W0
#check @Abalone.RX.gray_nonW0_iff
#print axioms Abalone.RX.gray_nonW0_iff
#check @Abalone.RX.named_gray_step
#print axioms Abalone.RX.named_gray_step
#check @Abalone.RX.named_response
#print axioms Abalone.RX.named_response
#check @Abalone.RX.response_changes_named_marble
#print axioms Abalone.RX.response_changes_named_marble
#check @Abalone.RX.named_response_legal
#print axioms Abalone.RX.named_response_legal
#check @Abalone.RX.supported_target
#print axioms Abalone.RX.supported_target
#check @Abalone.RX.actual_entry
#print axioms Abalone.RX.actual_entry
#check @Abalone.RX.named_response_deterministic
#print axioms Abalone.RX.named_response_deterministic
#check @Abalone.RX.real_initial_entry
#print axioms Abalone.RX.real_initial_entry
#check @Abalone.RX.local_height
#print axioms Abalone.RX.local_height
#check @Abalone.RX.base_height
#print axioms Abalone.RX.base_height
#check @Abalone.RX.local_live
#print axioms Abalone.RX.local_live
#check @Abalone.RX.local_not_base
#print axioms Abalone.RX.local_not_base
#check @Abalone.RX.base_live
#print axioms Abalone.RX.base_live
#check @Abalone.RX.base_memory_is_handed
#print axioms Abalone.RX.base_memory_is_handed
#check @Abalone.RX.invalid_not_base
#print axioms Abalone.RX.invalid_not_base
#check @Abalone.RX.pending_not_base
#print axioms Abalone.RX.pending_not_base
#check @Abalone.RX.response_step
#print axioms Abalone.RX.response_step
#check @Abalone.RX.opponent_closed
#print axioms Abalone.RX.opponent_closed
#check @Abalone.RX.conditions
#print axioms Abalone.RX.conditions
#check @Abalone.RX.exists_named_response
#print axioms Abalone.RX.exists_named_response
#check @Abalone.RX.selected_is_named
#print axioms Abalone.RX.selected_is_named
#check @Abalone.RX.selected_enters_base
#print axioms Abalone.RX.selected_enters_base
#check @Abalone.RX.selected_exact
#print axioms Abalone.RX.selected_exact
#check @Abalone.RX.ranked
#print axioms Abalone.RX.ranked
#check @Abalone.RX.gate_rank
#print axioms Abalone.RX.gate_rank
#check @Abalone.RX.response_rank
#print axioms Abalone.RX.response_rank
#check @Abalone.RX.actual_controller_enters
#print axioms Abalone.RX.actual_controller_enters
#check @Abalone.RX.handoff_by_two
#print axioms Abalone.RX.handoff_by_two
#check @Abalone.RX.exists_entry_by_two
#print axioms Abalone.RX.exists_entry_by_two
#check @Abalone.RX.live_two_ply_prefix
#print axioms Abalone.RX.live_two_ply_prefix
#check @Abalone.RX.handoff_two_is_not_winWithin_two
#print axioms Abalone.RX.handoff_two_is_not_winWithin_two
#check @Abalone.RX.nonloss_of_bases
#print axioms Abalone.RX.nonloss_of_bases

-- Concrete X foundations, independently closed safety invariant, and unconditional X nonloss.
#check @AbstractGame.MemoryExtension.reach_of_lift
#print axioms AbstractGame.MemoryExtension.reach_of_lift
#check @AbstractGame.MemoryExtension.safeFrom_lift
#print axioms AbstractGame.MemoryExtension.safeFrom_lift
#check @AbstractGame.MemoryExtension.nonloss_lift
#print axioms AbstractGame.MemoryExtension.nonloss_lift
#check @Abalone.XFoundation.triple_cover
#print axioms Abalone.XFoundation.triple_cover
#check @Abalone.XFoundation.admitted_live
#print axioms Abalone.XFoundation.admitted_live
#check @Abalone.XFoundation.admitted_valid
#print axioms Abalone.XFoundation.admitted_valid
#check @Abalone.XFoundation.transform_count
#print axioms Abalone.XFoundation.transform_count
#check @Abalone.XFoundation.admitted_cover
#print axioms Abalone.XFoundation.admitted_cover
#check @Abalone.XFoundation.checked_centerCorner_I
#print axioms Abalone.XFoundation.checked_centerCorner_I
#check @Abalone.XFoundation.checked_centerCorner_L
#print axioms Abalone.XFoundation.checked_centerCorner_L
#check @Abalone.XFoundation.checked_centerCorner_H
#print axioms Abalone.XFoundation.checked_centerCorner_H
#check @Abalone.XFoundation.checked_centerCorner_R
#print axioms Abalone.XFoundation.checked_centerCorner_R
#check @Abalone.XFoundation.checked_centerInner_I
#print axioms Abalone.XFoundation.checked_centerInner_I
#check @Abalone.XFoundation.checked_centerInner_L
#print axioms Abalone.XFoundation.checked_centerInner_L
#check @Abalone.XFoundation.checked_centerInner_H
#print axioms Abalone.XFoundation.checked_centerInner_H
#check @Abalone.XFoundation.checked_centerInner_R
#print axioms Abalone.XFoundation.checked_centerInner_R
#check @Abalone.XFoundation.checked_centerEnd_I
#print axioms Abalone.XFoundation.checked_centerEnd_I
#check @Abalone.XFoundation.checked_centerEnd_L
#print axioms Abalone.XFoundation.checked_centerEnd_L
#check @Abalone.XFoundation.checked_centerEnd_H
#print axioms Abalone.XFoundation.checked_centerEnd_H
#check @Abalone.XFoundation.checked_centerEnd_R
#print axioms Abalone.XFoundation.checked_centerEnd_R
#check @Abalone.XFoundation.checked_endPair_I
#print axioms Abalone.XFoundation.checked_endPair_I
#check @Abalone.XFoundation.checked_endPair_L
#print axioms Abalone.XFoundation.checked_endPair_L
#check @Abalone.XFoundation.checked_endPair_H
#print axioms Abalone.XFoundation.checked_endPair_H
#check @Abalone.XFoundation.checked_endPair_R
#print axioms Abalone.XFoundation.checked_endPair_R
#check @Abalone.XFoundation.checked_corner_I
#print axioms Abalone.XFoundation.checked_corner_I
#check @Abalone.XFoundation.checked_corner_L
#print axioms Abalone.XFoundation.checked_corner_L
#check @Abalone.XFoundation.checked_corner_H
#print axioms Abalone.XFoundation.checked_corner_H
#check @Abalone.XFoundation.checked_corner_R
#print axioms Abalone.XFoundation.checked_corner_R
#check @Abalone.XFoundation.checked_immediate_I
#print axioms Abalone.XFoundation.checked_immediate_I
#check @Abalone.XFoundation.checked_immediate_L
#print axioms Abalone.XFoundation.checked_immediate_L
#check @Abalone.XFoundation.checked_immediate_H
#print axioms Abalone.XFoundation.checked_immediate_H
#check @Abalone.XFoundation.checked_immediate_R
#print axioms Abalone.XFoundation.checked_immediate_R
#check @Abalone.XFoundation.checked_family
#print axioms Abalone.XFoundation.checked_family
#check @Abalone.XFoundation.checked_board
#print axioms Abalone.XFoundation.checked_board
#check @Abalone.XFoundation.own_preferred
#print axioms Abalone.XFoundation.own_preferred
#check @Abalone.XFoundation.preferred_target
#print axioms Abalone.XFoundation.preferred_target
#check @Abalone.XFoundation.opponent_closed
#print axioms Abalone.XFoundation.opponent_closed
#check @Abalone.XFoundation.selected_preferred
#print axioms Abalone.XFoundation.selected_preferred
#check @Abalone.XFoundation.selected_immediate_wins
#print axioms Abalone.XFoundation.selected_immediate_wins
#check @Abalone.XFoundation.terminalBases_safe
#print axioms Abalone.XFoundation.terminalBases_safe
#check @Abalone.XFoundation.strategy_safe
#print axioms Abalone.XFoundation.strategy_safe
#check @Abalone.XFoundation.strategy_first_choice
#print axioms Abalone.XFoundation.strategy_first_choice
#check @Abalone.XFoundation.strategy_immediate_wins
#print axioms Abalone.XFoundation.strategy_immediate_wins
#check @Abalone.XFoundation.nonloss
#print axioms Abalone.XFoundation.nonloss
#check @Abalone.RXComplete.immediate_frontier
#print axioms Abalone.RXComplete.immediate_frontier
#check @Abalone.RXComplete.supported_frontier
#print axioms Abalone.RXComplete.supported_frontier
#check @Abalone.RXComplete.base_admitted
#print axioms Abalone.RXComplete.base_admitted
#check @Abalone.RXComplete.bases_safe
#print axioms Abalone.RXComplete.bases_safe
#check @Abalone.RXComplete.bases_keep_handed
#print axioms Abalone.RXComplete.bases_keep_handed
#check @Abalone.RXComplete.immediate_base_choice_wins
#print axioms Abalone.RXComplete.immediate_base_choice_wins
#check @Abalone.RXComplete.base_nonloss
#print axioms Abalone.RXComplete.base_nonloss
#check @Abalone.RXComplete.strategy_safe
#print axioms Abalone.RXComplete.strategy_safe
#check @Abalone.RXComplete.nonloss
#print axioms Abalone.RXComplete.nonloss
#check @Abalone.RXComplete.boardStrategy_safe
#print axioms Abalone.RXComplete.boardStrategy_safe
#check @Abalone.RXComplete.prescribed_response
#print axioms Abalone.RXComplete.prescribed_response
#check @Abalone.RXComplete.handoff_by_two
#print axioms Abalone.RXComplete.handoff_by_two
#check @Abalone.RControllerCover.findGate_sound
#print axioms Abalone.RControllerCover.findGate_sound
#check @Abalone.RControllerCover.gate_height_bound
#print axioms Abalone.RControllerCover.gate_height_bound
#check @Abalone.RControllerCover.gate_no_gray_threat
#print axioms Abalone.RControllerCover.gate_no_gray_threat
#check @Abalone.RControllerCover.gate_nonbase_matches
#print axioms Abalone.RControllerCover.gate_nonbase_matches
#check @Abalone.RControllerCover.gate_nonbase_no_completion
#print axioms Abalone.RControllerCover.gate_nonbase_no_completion
#check @Abalone.RControllerCover.gate_positive
#print axioms Abalone.RControllerCover.gate_positive
#check @Abalone.RControllerCover.gate_shape
#print axioms Abalone.RControllerCover.gate_shape
#check @Abalone.RControllerCover.gate_sound
#print axioms Abalone.RControllerCover.gate_sound
#check @Abalone.RControllerCover.gate_turn
#print axioms Abalone.RControllerCover.gate_turn
#check @Abalone.REntry.checked_abc
#print axioms Abalone.REntry.checked_abc
#check @Abalone.REntry.checked_abd
#print axioms Abalone.REntry.checked_abd
#check @Abalone.REntry.checked_abe
#print axioms Abalone.REntry.checked_abe
#check @Abalone.REntry.checked_abf
#print axioms Abalone.REntry.checked_abf
#check @Abalone.REntry.checked_abg
#print axioms Abalone.REntry.checked_abg
#check @Abalone.REntry.checked_abh
#print axioms Abalone.REntry.checked_abh
#check @Abalone.REntry.checked_abi
#print axioms Abalone.REntry.checked_abi
#check @Abalone.REntry.checked_abj
#print axioms Abalone.REntry.checked_abj
#check @Abalone.REntry.checked_acd
#print axioms Abalone.REntry.checked_acd
#check @Abalone.REntry.checked_ace
#print axioms Abalone.REntry.checked_ace
#check @Abalone.REntry.checked_acf
#print axioms Abalone.REntry.checked_acf
#check @Abalone.REntry.checked_acg
#print axioms Abalone.REntry.checked_acg
#check @Abalone.REntry.checked_ach
#print axioms Abalone.REntry.checked_ach
#check @Abalone.REntry.checked_aci
#print axioms Abalone.REntry.checked_aci
#check @Abalone.REntry.checked_acj
#print axioms Abalone.REntry.checked_acj
#check @Abalone.REntry.checked_ade
#print axioms Abalone.REntry.checked_ade
#check @Abalone.REntry.checked_adf
#print axioms Abalone.REntry.checked_adf
#check @Abalone.REntry.checked_adg
#print axioms Abalone.REntry.checked_adg
#check @Abalone.REntry.checked_adh
#print axioms Abalone.REntry.checked_adh
#check @Abalone.REntry.checked_adi
#print axioms Abalone.REntry.checked_adi
#check @Abalone.REntry.checked_adj
#print axioms Abalone.REntry.checked_adj
#check @Abalone.REntry.checked_aef
#print axioms Abalone.REntry.checked_aef
#check @Abalone.REntry.checked_aeg
#print axioms Abalone.REntry.checked_aeg
#check @Abalone.REntry.checked_aeh
#print axioms Abalone.REntry.checked_aeh
#check @Abalone.REntry.checked_aei
#print axioms Abalone.REntry.checked_aei
#check @Abalone.REntry.checked_aej
#print axioms Abalone.REntry.checked_aej
#check @Abalone.REntry.checked_afg
#print axioms Abalone.REntry.checked_afg
#check @Abalone.REntry.checked_afh
#print axioms Abalone.REntry.checked_afh
#check @Abalone.REntry.checked_afi
#print axioms Abalone.REntry.checked_afi
#check @Abalone.REntry.checked_afj
#print axioms Abalone.REntry.checked_afj
#check @Abalone.REntry.checked_agh
#print axioms Abalone.REntry.checked_agh
#check @Abalone.REntry.checked_agi
#print axioms Abalone.REntry.checked_agi
#check @Abalone.REntry.checked_agj
#print axioms Abalone.REntry.checked_agj
#check @Abalone.REntry.checked_ahi
#print axioms Abalone.REntry.checked_ahi
#check @Abalone.REntry.checked_ahj
#print axioms Abalone.REntry.checked_ahj
#check @Abalone.REntry.checked_aij
#print axioms Abalone.REntry.checked_aij
#check @Abalone.REntry.checked_all
#print axioms Abalone.REntry.checked_all
#check @Abalone.REntry.checked_bcd
#print axioms Abalone.REntry.checked_bcd
#check @Abalone.REntry.checked_bce
#print axioms Abalone.REntry.checked_bce
#check @Abalone.REntry.checked_bcf
#print axioms Abalone.REntry.checked_bcf
#check @Abalone.REntry.checked_bcg
#print axioms Abalone.REntry.checked_bcg
#check @Abalone.REntry.checked_bch
#print axioms Abalone.REntry.checked_bch
#check @Abalone.REntry.checked_bci
#print axioms Abalone.REntry.checked_bci
#check @Abalone.REntry.checked_bcj
#print axioms Abalone.REntry.checked_bcj
#check @Abalone.REntry.checked_bde
#print axioms Abalone.REntry.checked_bde
#check @Abalone.REntry.checked_bdf
#print axioms Abalone.REntry.checked_bdf
#check @Abalone.REntry.checked_bdg
#print axioms Abalone.REntry.checked_bdg
#check @Abalone.REntry.checked_bdh
#print axioms Abalone.REntry.checked_bdh
#check @Abalone.REntry.checked_bdi
#print axioms Abalone.REntry.checked_bdi
#check @Abalone.REntry.checked_bdj
#print axioms Abalone.REntry.checked_bdj
#check @Abalone.REntry.checked_bef
#print axioms Abalone.REntry.checked_bef
#check @Abalone.REntry.checked_beg
#print axioms Abalone.REntry.checked_beg
#check @Abalone.REntry.checked_beh
#print axioms Abalone.REntry.checked_beh
#check @Abalone.REntry.checked_bei
#print axioms Abalone.REntry.checked_bei
#check @Abalone.REntry.checked_bej
#print axioms Abalone.REntry.checked_bej
#check @Abalone.REntry.checked_bfg
#print axioms Abalone.REntry.checked_bfg
#check @Abalone.REntry.checked_bfh
#print axioms Abalone.REntry.checked_bfh
#check @Abalone.REntry.checked_bfi
#print axioms Abalone.REntry.checked_bfi
#check @Abalone.REntry.checked_bfj
#print axioms Abalone.REntry.checked_bfj
#check @Abalone.REntry.checked_bgh
#print axioms Abalone.REntry.checked_bgh
#check @Abalone.REntry.checked_bgi
#print axioms Abalone.REntry.checked_bgi
#check @Abalone.REntry.checked_bgj
#print axioms Abalone.REntry.checked_bgj
#check @Abalone.REntry.checked_bhi
#print axioms Abalone.REntry.checked_bhi
#check @Abalone.REntry.checked_bhj
#print axioms Abalone.REntry.checked_bhj
#check @Abalone.REntry.checked_bij
#print axioms Abalone.REntry.checked_bij
#check @Abalone.REntry.checked_board
#print axioms Abalone.REntry.checked_board
#check @Abalone.REntry.checked_cde
#print axioms Abalone.REntry.checked_cde
#check @Abalone.REntry.checked_cdf
#print axioms Abalone.REntry.checked_cdf
#check @Abalone.REntry.checked_cdg
#print axioms Abalone.REntry.checked_cdg
#check @Abalone.REntry.checked_cdh
#print axioms Abalone.REntry.checked_cdh
#check @Abalone.REntry.checked_cdi
#print axioms Abalone.REntry.checked_cdi
#check @Abalone.REntry.checked_cdj
#print axioms Abalone.REntry.checked_cdj
#check @Abalone.REntry.checked_cef
#print axioms Abalone.REntry.checked_cef
#check @Abalone.REntry.checked_ceg
#print axioms Abalone.REntry.checked_ceg
#check @Abalone.REntry.checked_ceh
#print axioms Abalone.REntry.checked_ceh
#check @Abalone.REntry.checked_cei
#print axioms Abalone.REntry.checked_cei
#check @Abalone.REntry.checked_cej
#print axioms Abalone.REntry.checked_cej
#check @Abalone.REntry.checked_cfg
#print axioms Abalone.REntry.checked_cfg
#check @Abalone.REntry.checked_cfh
#print axioms Abalone.REntry.checked_cfh
#check @Abalone.REntry.checked_cfi
#print axioms Abalone.REntry.checked_cfi
#check @Abalone.REntry.checked_cfj
#print axioms Abalone.REntry.checked_cfj
#check @Abalone.REntry.checked_cgh
#print axioms Abalone.REntry.checked_cgh
#check @Abalone.REntry.checked_cgi
#print axioms Abalone.REntry.checked_cgi
#check @Abalone.REntry.checked_cgj
#print axioms Abalone.REntry.checked_cgj
#check @Abalone.REntry.checked_chi
#print axioms Abalone.REntry.checked_chi
#check @Abalone.REntry.checked_chj
#print axioms Abalone.REntry.checked_chj
#check @Abalone.REntry.checked_cij
#print axioms Abalone.REntry.checked_cij
#check @Abalone.REntry.checked_def
#print axioms Abalone.REntry.checked_def
#check @Abalone.REntry.checked_deg
#print axioms Abalone.REntry.checked_deg
#check @Abalone.REntry.checked_deh
#print axioms Abalone.REntry.checked_deh
#check @Abalone.REntry.checked_dei
#print axioms Abalone.REntry.checked_dei
#check @Abalone.REntry.checked_dej
#print axioms Abalone.REntry.checked_dej
#check @Abalone.REntry.checked_dfg
#print axioms Abalone.REntry.checked_dfg
#check @Abalone.REntry.checked_dfh
#print axioms Abalone.REntry.checked_dfh
#check @Abalone.REntry.checked_dfi
#print axioms Abalone.REntry.checked_dfi
#check @Abalone.REntry.checked_dfj
#print axioms Abalone.REntry.checked_dfj
#check @Abalone.REntry.checked_dgh
#print axioms Abalone.REntry.checked_dgh
#check @Abalone.REntry.checked_dgi
#print axioms Abalone.REntry.checked_dgi
#check @Abalone.REntry.checked_dgj
#print axioms Abalone.REntry.checked_dgj
#check @Abalone.REntry.checked_dhi
#print axioms Abalone.REntry.checked_dhi
#check @Abalone.REntry.checked_dhj
#print axioms Abalone.REntry.checked_dhj
#check @Abalone.REntry.checked_dij
#print axioms Abalone.REntry.checked_dij
#check @Abalone.REntry.checked_efg
#print axioms Abalone.REntry.checked_efg
#check @Abalone.REntry.checked_efh
#print axioms Abalone.REntry.checked_efh
#check @Abalone.REntry.checked_efi
#print axioms Abalone.REntry.checked_efi
#check @Abalone.REntry.checked_efj
#print axioms Abalone.REntry.checked_efj
#check @Abalone.REntry.checked_egh
#print axioms Abalone.REntry.checked_egh
#check @Abalone.REntry.checked_egi
#print axioms Abalone.REntry.checked_egi
#check @Abalone.REntry.checked_egj
#print axioms Abalone.REntry.checked_egj
#check @Abalone.REntry.checked_ehi
#print axioms Abalone.REntry.checked_ehi
#check @Abalone.REntry.checked_ehj
#print axioms Abalone.REntry.checked_ehj
#check @Abalone.REntry.checked_eij
#print axioms Abalone.REntry.checked_eij
#check @Abalone.REntry.checked_fgh
#print axioms Abalone.REntry.checked_fgh
#check @Abalone.REntry.checked_fgi
#print axioms Abalone.REntry.checked_fgi
#check @Abalone.REntry.checked_fgj
#print axioms Abalone.REntry.checked_fgj
#check @Abalone.REntry.checked_fhi
#print axioms Abalone.REntry.checked_fhi
#check @Abalone.REntry.checked_fhj
#print axioms Abalone.REntry.checked_fhj
#check @Abalone.REntry.checked_fij
#print axioms Abalone.REntry.checked_fij
#check @Abalone.REntry.checked_ghi
#print axioms Abalone.REntry.checked_ghi
#check @Abalone.REntry.checked_ghj
#print axioms Abalone.REntry.checked_ghj
#check @Abalone.REntry.checked_gij
#print axioms Abalone.REntry.checked_gij
#check @Abalone.REntry.checked_hij
#print axioms Abalone.REntry.checked_hij
#check @Abalone.REntry.source_cover
#print axioms Abalone.REntry.source_cover
#check @Abalone.REntry.tripleWords_eq
#print axioms Abalone.REntry.tripleWords_eq
#check @Abalone.RFoundation.admitted_cover
#print axioms Abalone.RFoundation.admitted_cover
#check @Abalone.RFoundation.admitted_live
#print axioms Abalone.RFoundation.admitted_live
#check @Abalone.RFoundation.admitted_valid
#print axioms Abalone.RFoundation.admitted_valid
#check @Abalone.RFoundation.center_admitted
#print axioms Abalone.RFoundation.center_admitted
#check @Abalone.RFoundation.checked_abc
#print axioms Abalone.RFoundation.checked_abc
#check @Abalone.RFoundation.checked_abd
#print axioms Abalone.RFoundation.checked_abd
#check @Abalone.RFoundation.checked_abe
#print axioms Abalone.RFoundation.checked_abe
#check @Abalone.RFoundation.checked_abf
#print axioms Abalone.RFoundation.checked_abf
#check @Abalone.RFoundation.checked_abg
#print axioms Abalone.RFoundation.checked_abg
#check @Abalone.RFoundation.checked_abh
#print axioms Abalone.RFoundation.checked_abh
#check @Abalone.RFoundation.checked_abi
#print axioms Abalone.RFoundation.checked_abi
#check @Abalone.RFoundation.checked_abj
#print axioms Abalone.RFoundation.checked_abj
#check @Abalone.RFoundation.checked_acd
#print axioms Abalone.RFoundation.checked_acd
#check @Abalone.RFoundation.checked_ace
#print axioms Abalone.RFoundation.checked_ace
#check @Abalone.RFoundation.checked_acf
#print axioms Abalone.RFoundation.checked_acf
#check @Abalone.RFoundation.checked_acg
#print axioms Abalone.RFoundation.checked_acg
#check @Abalone.RFoundation.checked_ach
#print axioms Abalone.RFoundation.checked_ach
#check @Abalone.RFoundation.checked_aci
#print axioms Abalone.RFoundation.checked_aci
#check @Abalone.RFoundation.checked_acj
#print axioms Abalone.RFoundation.checked_acj
#check @Abalone.RFoundation.checked_ade
#print axioms Abalone.RFoundation.checked_ade
#check @Abalone.RFoundation.checked_adf
#print axioms Abalone.RFoundation.checked_adf
#check @Abalone.RFoundation.checked_adg
#print axioms Abalone.RFoundation.checked_adg
#check @Abalone.RFoundation.checked_adh
#print axioms Abalone.RFoundation.checked_adh
#check @Abalone.RFoundation.checked_adi
#print axioms Abalone.RFoundation.checked_adi
#check @Abalone.RFoundation.checked_adj
#print axioms Abalone.RFoundation.checked_adj
#check @Abalone.RFoundation.checked_aef
#print axioms Abalone.RFoundation.checked_aef
#check @Abalone.RFoundation.checked_aeg
#print axioms Abalone.RFoundation.checked_aeg
#check @Abalone.RFoundation.checked_aeh
#print axioms Abalone.RFoundation.checked_aeh
#check @Abalone.RFoundation.checked_aei
#print axioms Abalone.RFoundation.checked_aei
#check @Abalone.RFoundation.checked_aej
#print axioms Abalone.RFoundation.checked_aej
#check @Abalone.RFoundation.checked_afg
#print axioms Abalone.RFoundation.checked_afg
#check @Abalone.RFoundation.checked_afh
#print axioms Abalone.RFoundation.checked_afh
#check @Abalone.RFoundation.checked_afi
#print axioms Abalone.RFoundation.checked_afi
#check @Abalone.RFoundation.checked_afj
#print axioms Abalone.RFoundation.checked_afj
#check @Abalone.RFoundation.checked_agh
#print axioms Abalone.RFoundation.checked_agh
#check @Abalone.RFoundation.checked_agi
#print axioms Abalone.RFoundation.checked_agi
#check @Abalone.RFoundation.checked_agj
#print axioms Abalone.RFoundation.checked_agj
#check @Abalone.RFoundation.checked_ahi
#print axioms Abalone.RFoundation.checked_ahi
#check @Abalone.RFoundation.checked_ahj
#print axioms Abalone.RFoundation.checked_ahj
#check @Abalone.RFoundation.checked_aij
#print axioms Abalone.RFoundation.checked_aij
#check @Abalone.RFoundation.checked_all
#print axioms Abalone.RFoundation.checked_all
#check @Abalone.RFoundation.checked_bcd
#print axioms Abalone.RFoundation.checked_bcd
#check @Abalone.RFoundation.checked_bce
#print axioms Abalone.RFoundation.checked_bce
#check @Abalone.RFoundation.checked_bcf
#print axioms Abalone.RFoundation.checked_bcf
#check @Abalone.RFoundation.checked_bcg
#print axioms Abalone.RFoundation.checked_bcg
#check @Abalone.RFoundation.checked_bch
#print axioms Abalone.RFoundation.checked_bch
#check @Abalone.RFoundation.checked_bci
#print axioms Abalone.RFoundation.checked_bci
#check @Abalone.RFoundation.checked_bcj
#print axioms Abalone.RFoundation.checked_bcj
#check @Abalone.RFoundation.checked_bde
#print axioms Abalone.RFoundation.checked_bde
#check @Abalone.RFoundation.checked_bdf
#print axioms Abalone.RFoundation.checked_bdf
#check @Abalone.RFoundation.checked_bdg
#print axioms Abalone.RFoundation.checked_bdg
#check @Abalone.RFoundation.checked_bdh
#print axioms Abalone.RFoundation.checked_bdh
#check @Abalone.RFoundation.checked_bdi
#print axioms Abalone.RFoundation.checked_bdi
#check @Abalone.RFoundation.checked_bdj
#print axioms Abalone.RFoundation.checked_bdj
#check @Abalone.RFoundation.checked_bef
#print axioms Abalone.RFoundation.checked_bef
#check @Abalone.RFoundation.checked_beg
#print axioms Abalone.RFoundation.checked_beg
#check @Abalone.RFoundation.checked_beh
#print axioms Abalone.RFoundation.checked_beh
#check @Abalone.RFoundation.checked_bei
#print axioms Abalone.RFoundation.checked_bei
#check @Abalone.RFoundation.checked_bej
#print axioms Abalone.RFoundation.checked_bej
#check @Abalone.RFoundation.checked_bfg
#print axioms Abalone.RFoundation.checked_bfg
#check @Abalone.RFoundation.checked_bfh
#print axioms Abalone.RFoundation.checked_bfh
#check @Abalone.RFoundation.checked_bfi
#print axioms Abalone.RFoundation.checked_bfi
#check @Abalone.RFoundation.checked_bfj
#print axioms Abalone.RFoundation.checked_bfj
#check @Abalone.RFoundation.checked_bgh
#print axioms Abalone.RFoundation.checked_bgh
#check @Abalone.RFoundation.checked_bgi
#print axioms Abalone.RFoundation.checked_bgi
#check @Abalone.RFoundation.checked_bgj
#print axioms Abalone.RFoundation.checked_bgj
#check @Abalone.RFoundation.checked_bhi
#print axioms Abalone.RFoundation.checked_bhi
#check @Abalone.RFoundation.checked_bhj
#print axioms Abalone.RFoundation.checked_bhj
#check @Abalone.RFoundation.checked_bij
#print axioms Abalone.RFoundation.checked_bij
#check @Abalone.RFoundation.checked_board
#print axioms Abalone.RFoundation.checked_board
#check @Abalone.RFoundation.checked_cde
#print axioms Abalone.RFoundation.checked_cde
#check @Abalone.RFoundation.checked_cdf
#print axioms Abalone.RFoundation.checked_cdf
#check @Abalone.RFoundation.checked_cdg
#print axioms Abalone.RFoundation.checked_cdg
#check @Abalone.RFoundation.checked_cdh
#print axioms Abalone.RFoundation.checked_cdh
#check @Abalone.RFoundation.checked_cdi
#print axioms Abalone.RFoundation.checked_cdi
#check @Abalone.RFoundation.checked_cdj
#print axioms Abalone.RFoundation.checked_cdj
#check @Abalone.RFoundation.checked_cef
#print axioms Abalone.RFoundation.checked_cef
#check @Abalone.RFoundation.checked_ceg
#print axioms Abalone.RFoundation.checked_ceg
#check @Abalone.RFoundation.checked_ceh
#print axioms Abalone.RFoundation.checked_ceh
#check @Abalone.RFoundation.checked_cei
#print axioms Abalone.RFoundation.checked_cei
#check @Abalone.RFoundation.checked_cej
#print axioms Abalone.RFoundation.checked_cej
#check @Abalone.RFoundation.checked_cfg
#print axioms Abalone.RFoundation.checked_cfg
#check @Abalone.RFoundation.checked_cfh
#print axioms Abalone.RFoundation.checked_cfh
#check @Abalone.RFoundation.checked_cfi
#print axioms Abalone.RFoundation.checked_cfi
#check @Abalone.RFoundation.checked_cfj
#print axioms Abalone.RFoundation.checked_cfj
#check @Abalone.RFoundation.checked_cgh
#print axioms Abalone.RFoundation.checked_cgh
#check @Abalone.RFoundation.checked_cgi
#print axioms Abalone.RFoundation.checked_cgi
#check @Abalone.RFoundation.checked_cgj
#print axioms Abalone.RFoundation.checked_cgj
#check @Abalone.RFoundation.checked_chi
#print axioms Abalone.RFoundation.checked_chi
#check @Abalone.RFoundation.checked_chj
#print axioms Abalone.RFoundation.checked_chj
#check @Abalone.RFoundation.checked_cij
#print axioms Abalone.RFoundation.checked_cij
#check @Abalone.RFoundation.checked_def
#print axioms Abalone.RFoundation.checked_def
#check @Abalone.RFoundation.checked_deg
#print axioms Abalone.RFoundation.checked_deg
#check @Abalone.RFoundation.checked_deh
#print axioms Abalone.RFoundation.checked_deh
#check @Abalone.RFoundation.checked_dei
#print axioms Abalone.RFoundation.checked_dei
#check @Abalone.RFoundation.checked_dej
#print axioms Abalone.RFoundation.checked_dej
#check @Abalone.RFoundation.checked_dfg
#print axioms Abalone.RFoundation.checked_dfg
#check @Abalone.RFoundation.checked_dfh
#print axioms Abalone.RFoundation.checked_dfh
#check @Abalone.RFoundation.checked_dfi
#print axioms Abalone.RFoundation.checked_dfi
#check @Abalone.RFoundation.checked_dfj
#print axioms Abalone.RFoundation.checked_dfj
#check @Abalone.RFoundation.checked_dgh
#print axioms Abalone.RFoundation.checked_dgh
#check @Abalone.RFoundation.checked_dgi
#print axioms Abalone.RFoundation.checked_dgi
#check @Abalone.RFoundation.checked_dgj
#print axioms Abalone.RFoundation.checked_dgj
#check @Abalone.RFoundation.checked_dhi
#print axioms Abalone.RFoundation.checked_dhi
#check @Abalone.RFoundation.checked_dhj
#print axioms Abalone.RFoundation.checked_dhj
#check @Abalone.RFoundation.checked_dij
#print axioms Abalone.RFoundation.checked_dij
#check @Abalone.RFoundation.checked_efg
#print axioms Abalone.RFoundation.checked_efg
#check @Abalone.RFoundation.checked_efh
#print axioms Abalone.RFoundation.checked_efh
#check @Abalone.RFoundation.checked_efi
#print axioms Abalone.RFoundation.checked_efi
#check @Abalone.RFoundation.checked_efj
#print axioms Abalone.RFoundation.checked_efj
#check @Abalone.RFoundation.checked_egh
#print axioms Abalone.RFoundation.checked_egh
#check @Abalone.RFoundation.checked_egi
#print axioms Abalone.RFoundation.checked_egi
#check @Abalone.RFoundation.checked_egj
#print axioms Abalone.RFoundation.checked_egj
#check @Abalone.RFoundation.checked_ehi
#print axioms Abalone.RFoundation.checked_ehi
#check @Abalone.RFoundation.checked_ehj
#print axioms Abalone.RFoundation.checked_ehj
#check @Abalone.RFoundation.checked_eij
#print axioms Abalone.RFoundation.checked_eij
#check @Abalone.RFoundation.checked_family
#print axioms Abalone.RFoundation.checked_family
#check @Abalone.RFoundation.checked_fgh
#print axioms Abalone.RFoundation.checked_fgh
#check @Abalone.RFoundation.checked_fgi
#print axioms Abalone.RFoundation.checked_fgi
#check @Abalone.RFoundation.checked_fgj
#print axioms Abalone.RFoundation.checked_fgj
#check @Abalone.RFoundation.checked_fhi
#print axioms Abalone.RFoundation.checked_fhi
#check @Abalone.RFoundation.checked_fhj
#print axioms Abalone.RFoundation.checked_fhj
#check @Abalone.RFoundation.checked_fij
#print axioms Abalone.RFoundation.checked_fij
#check @Abalone.RFoundation.checked_ghi
#print axioms Abalone.RFoundation.checked_ghi
#check @Abalone.RFoundation.checked_ghj
#print axioms Abalone.RFoundation.checked_ghj
#check @Abalone.RFoundation.checked_gij
#print axioms Abalone.RFoundation.checked_gij
#check @Abalone.RFoundation.checked_hij
#print axioms Abalone.RFoundation.checked_hij
#check @Abalone.RFoundation.completion_admitted
#print axioms Abalone.RFoundation.completion_admitted
#check @Abalone.RFoundation.enter_handed_admitted
#print axioms Abalone.RFoundation.enter_handed_admitted
#check @Abalone.RFoundation.enter_handed_entry
#print axioms Abalone.RFoundation.enter_handed_entry
#check @Abalone.RFoundation.gate_base_admitted
#print axioms Abalone.RFoundation.gate_base_admitted
#check @Abalone.RFoundation.immediate_admitted
#print axioms Abalone.RFoundation.immediate_admitted
#check @Abalone.RFoundation.initial_handed_admitted
#print axioms Abalone.RFoundation.initial_handed_admitted
#check @Abalone.RFoundation.initial_handed_entry
#print axioms Abalone.RFoundation.initial_handed_entry
#check @Abalone.RFoundation.nonloss
#print axioms Abalone.RFoundation.nonloss
#check @Abalone.RFoundation.opponent_closed
#print axioms Abalone.RFoundation.opponent_closed
#check @Abalone.RFoundation.own_preferred
#print axioms Abalone.RFoundation.own_preferred
#check @Abalone.RFoundation.preferred_target
#print axioms Abalone.RFoundation.preferred_target
#check @Abalone.RFoundation.robust_admitted
#print axioms Abalone.RFoundation.robust_admitted
#check @Abalone.RFoundation.selected_immediate_wins
#print axioms Abalone.RFoundation.selected_immediate_wins
#check @Abalone.RFoundation.selected_preferred
#print axioms Abalone.RFoundation.selected_preferred
#check @Abalone.RFoundation.strategy_first_choice
#print axioms Abalone.RFoundation.strategy_first_choice
#check @Abalone.RFoundation.strategy_immediate_wins
#print axioms Abalone.RFoundation.strategy_immediate_wins
#check @Abalone.RFoundation.strategy_safe
#print axioms Abalone.RFoundation.strategy_safe
#check @Abalone.RFoundation.terminalBases_safe
#print axioms Abalone.RFoundation.terminalBases_safe
#check @Abalone.RFoundation.tripleWords_eq
#print axioms Abalone.RFoundation.tripleWords_eq
#check @Abalone.RGate.base_admitted
#print axioms Abalone.RGate.base_admitted
#check @Abalone.RGate.base_nonloss
#print axioms Abalone.RGate.base_nonloss
#check @Abalone.RGate.bases_safe
#print axioms Abalone.RGate.bases_safe
#check @Abalone.RGate.boardStrategy_safe
#print axioms Abalone.RGate.boardStrategy_safe
#check @Abalone.RGate.board_of_frame
#print axioms Abalone.RGate.board_of_frame
#check @Abalone.RGate.checked_abe_H
#print axioms Abalone.RGate.checked_abe_H
#check @Abalone.RGate.checked_abe_I
#print axioms Abalone.RGate.checked_abe_I
#check @Abalone.RGate.checked_abe_L
#print axioms Abalone.RGate.checked_abe_L
#check @Abalone.RGate.checked_abe_R
#print axioms Abalone.RGate.checked_abe_R
#check @Abalone.RGate.checked_abf_H
#print axioms Abalone.RGate.checked_abf_H
#check @Abalone.RGate.checked_abf_I
#print axioms Abalone.RGate.checked_abf_I
#check @Abalone.RGate.checked_abf_L
#print axioms Abalone.RGate.checked_abf_L
#check @Abalone.RGate.checked_abf_R
#print axioms Abalone.RGate.checked_abf_R
#check @Abalone.RGate.checked_ace_H
#print axioms Abalone.RGate.checked_ace_H
#check @Abalone.RGate.checked_ace_I
#print axioms Abalone.RGate.checked_ace_I
#check @Abalone.RGate.checked_ace_L
#print axioms Abalone.RGate.checked_ace_L
#check @Abalone.RGate.checked_ace_R
#print axioms Abalone.RGate.checked_ace_R
#check @Abalone.RGate.checked_aeh_H
#print axioms Abalone.RGate.checked_aeh_H
#check @Abalone.RGate.checked_aeh_I
#print axioms Abalone.RGate.checked_aeh_I
#check @Abalone.RGate.checked_aeh_L
#print axioms Abalone.RGate.checked_aeh_L
#check @Abalone.RGate.checked_aeh_R
#print axioms Abalone.RGate.checked_aeh_R
#check @Abalone.RGate.checked_aej_H
#print axioms Abalone.RGate.checked_aej_H
#check @Abalone.RGate.checked_aej_I
#print axioms Abalone.RGate.checked_aej_I
#check @Abalone.RGate.checked_aej_L
#print axioms Abalone.RGate.checked_aej_L
#check @Abalone.RGate.checked_aej_R
#print axioms Abalone.RGate.checked_aej_R
#check @Abalone.RGate.checked_afi_H
#print axioms Abalone.RGate.checked_afi_H
#check @Abalone.RGate.checked_afi_I
#print axioms Abalone.RGate.checked_afi_I
#check @Abalone.RGate.checked_afi_L
#print axioms Abalone.RGate.checked_afi_L
#check @Abalone.RGate.checked_afi_R
#print axioms Abalone.RGate.checked_afi_R
#check @Abalone.RGate.checked_all
#print axioms Abalone.RGate.checked_all
#check @Abalone.RGate.checked_bei_H
#print axioms Abalone.RGate.checked_bei_H
#check @Abalone.RGate.checked_bei_I
#print axioms Abalone.RGate.checked_bei_I
#check @Abalone.RGate.checked_bei_L
#print axioms Abalone.RGate.checked_bei_L
#check @Abalone.RGate.checked_bei_R
#print axioms Abalone.RGate.checked_bei_R
#check @Abalone.RGate.conditions
#print axioms Abalone.RGate.conditions
#check @Abalone.RGate.exists_named_response
#print axioms Abalone.RGate.exists_named_response
#check @Abalone.RGate.gate_rank_le_six
#print axioms Abalone.RGate.gate_rank_le_six
#check @Abalone.RGate.gate_shape_enum
#print axioms Abalone.RGate.gate_shape_enum
#check @Abalone.RGate.handoff_by_rank
#print axioms Abalone.RGate.handoff_by_rank
#check @Abalone.RGate.handoff_by_six
#print axioms Abalone.RGate.handoff_by_six
#check @Abalone.RGate.immediate_base
#print axioms Abalone.RGate.immediate_base
#check @Abalone.RGate.local_height_le_three
#print axioms Abalone.RGate.local_height_le_three
#check @Abalone.RGate.local_live
#print axioms Abalone.RGate.local_live
#check @Abalone.RGate.local_positive
#print axioms Abalone.RGate.local_positive
#check @Abalone.RGate.nonloss
#print axioms Abalone.RGate.nonloss
#check @Abalone.RGate.ranked
#print axioms Abalone.RGate.ranked
#check @Abalone.RGate.reply_checked
#print axioms Abalone.RGate.reply_checked
#check @Abalone.RGate.reply_live
#print axioms Abalone.RGate.reply_live
#check @Abalone.RGate.response_exists
#print axioms Abalone.RGate.response_exists
#check @Abalone.RGate.response_height
#print axioms Abalone.RGate.response_height
#check @Abalone.RGate.response_memory
#print axioms Abalone.RGate.response_memory
#check @Abalone.RGate.response_turn
#print axioms Abalone.RGate.response_turn
#check @Abalone.RGate.selected_spec
#print axioms Abalone.RGate.selected_spec
#check @Abalone.RGate.source_checked
#print axioms Abalone.RGate.source_checked
#check @Abalone.RGate.source_cover
#print axioms Abalone.RGate.source_cover
#check @Abalone.RGate.source_height_le_three
#print axioms Abalone.RGate.source_height_le_three
#check @Abalone.RGate.source_live
#print axioms Abalone.RGate.source_live
#check @Abalone.RGate.source_opponent
#print axioms Abalone.RGate.source_opponent
#check @Abalone.RGate.source_positive
#print axioms Abalone.RGate.source_positive
#check @Abalone.RGate.source_ref
#print axioms Abalone.RGate.source_ref
#check @Abalone.RGate.source_turn
#print axioms Abalone.RGate.source_turn
#check @Abalone.RGate.stepped_legal
#print axioms Abalone.RGate.stepped_legal
#check @Abalone.RGate.strategy_safe
#print axioms Abalone.RGate.strategy_safe
#check @Abalone.RGate.target_checked
#print axioms Abalone.RGate.target_checked
#check @Abalone.RSource.admitted_iff
#print axioms Abalone.RSource.admitted_iff
#check @Abalone.RSource.admitted_live
#print axioms Abalone.RSource.admitted_live
#check @Abalone.RSource.admitted_turn
#print axioms Abalone.RSource.admitted_turn
#check @Abalone.RSource.admitted_valid
#print axioms Abalone.RSource.admitted_valid
#check @Abalone.RSource.inOrbit_iff
#print axioms Abalone.RSource.inOrbit_iff
#check @Abalone.RSource.initial_not_invalid
#print axioms Abalone.RSource.initial_not_invalid
#check @Abalone.RSource.mem_answers_iff
#print axioms Abalone.RSource.mem_answers_iff
#check @Abalone.RSource.mem_targets_iff
#print axioms Abalone.RSource.mem_targets_iff
#check @Abalone.RSource.protectedSource_turn
#print axioms Abalone.RSource.protectedSource_turn
#check @Abalone.RSource.r0_iff
#print axioms Abalone.RSource.r0_iff
#check @Abalone.RSource.safeCenter_iff
#print axioms Abalone.RSource.safeCenter_iff
#check @Abalone.RSource.source_live
#print axioms Abalone.RSource.source_live
#check @Abalone.RSource.source_turn
#print axioms Abalone.RSource.source_turn
#check @Abalone.RTI.actual_nonloss
#print axioms Abalone.RTI.actual_nonloss
#check @Abalone.RTI.actual_source
#print axioms Abalone.RTI.actual_source
#check @Abalone.RTI.base_nonloss
#print axioms Abalone.RTI.base_nonloss
#check @Abalone.RTI.base_nonloss_of_missing
#print axioms Abalone.RTI.base_nonloss_of_missing
#check @Abalone.RTI.bases_keep_handed
#print axioms Abalone.RTI.bases_keep_handed
#check @Abalone.RTI.bases_safe
#print axioms Abalone.RTI.bases_safe
#check @Abalone.RTI.boardBase_safe
#print axioms Abalone.RTI.boardBase_safe
#check @Abalone.RTI.boardStrategy_safe
#print axioms Abalone.RTI.boardStrategy_safe
#check @Abalone.RTI.checked_T_I
#print axioms Abalone.RTI.checked_T_I
#check @Abalone.RTI.conditions
#print axioms Abalone.RTI.conditions
#check @Abalone.RTI.exists_handoff_by_two
#print axioms Abalone.RTI.exists_handoff_by_two
#check @Abalone.RTI.exists_named_response
#print axioms Abalone.RTI.exists_named_response
#check @Abalone.RTI.foundation_of_check
#print axioms Abalone.RTI.foundation_of_check
#check @Abalone.RTI.gate_rank
#print axioms Abalone.RTI.gate_rank
#check @Abalone.RTI.handed_exact
#print axioms Abalone.RTI.handed_exact
#check @Abalone.RTI.handed_height
#print axioms Abalone.RTI.handed_height
#check @Abalone.RTI.handoff_by_two
#print axioms Abalone.RTI.handoff_by_two
#check @Abalone.RTI.immediate_base
#print axioms Abalone.RTI.immediate_base
#check @Abalone.RTI.local_height
#print axioms Abalone.RTI.local_height
#check @Abalone.RTI.local_live
#print axioms Abalone.RTI.local_live
#check @Abalone.RTI.missing_admitted
#print axioms Abalone.RTI.missing_admitted
#check @Abalone.RTI.missing_check
#print axioms Abalone.RTI.missing_check
#check @Abalone.RTI.missing_checked
#print axioms Abalone.RTI.missing_checked
#check @Abalone.RTI.named_exists_handoff_by_two
#print axioms Abalone.RTI.named_exists_handoff_by_two
#check @Abalone.RTI.named_nonloss_of_missing
#print axioms Abalone.RTI.named_nonloss_of_missing
#check @Abalone.RTI.nonloss
#print axioms Abalone.RTI.nonloss
#check @Abalone.RTI.nonloss_of_foundations
#print axioms Abalone.RTI.nonloss_of_foundations
#check @Abalone.RTI.nonloss_of_missing
#print axioms Abalone.RTI.nonloss_of_missing
#check @Abalone.RTI.ranked
#print axioms Abalone.RTI.ranked
#check @Abalone.RTI.reply_checked
#print axioms Abalone.RTI.reply_checked
#check @Abalone.RTI.reply_live
#print axioms Abalone.RTI.reply_live
#check @Abalone.RTI.reply_turn
#print axioms Abalone.RTI.reply_turn
#check @Abalone.RTI.response_exists
#print axioms Abalone.RTI.response_exists
#check @Abalone.RTI.response_memory
#print axioms Abalone.RTI.response_memory
#check @Abalone.RTI.selected_controller_step
#print axioms Abalone.RTI.selected_controller_step
#check @Abalone.RTI.selected_spec
#print axioms Abalone.RTI.selected_spec
#check @Abalone.RTI.source_active
#print axioms Abalone.RTI.source_active
#check @Abalone.RTI.source_checked
#print axioms Abalone.RTI.source_checked
#check @Abalone.RTI.source_facts
#print axioms Abalone.RTI.source_facts
#check @Abalone.RTI.source_of_frame
#print axioms Abalone.RTI.source_of_frame
#check @Abalone.RTI.spec_reply_checked
#print axioms Abalone.RTI.spec_reply_checked
#check @Abalone.RTI.strategy_safe
#print axioms Abalone.RTI.strategy_safe
#check @Abalone.RTI.winningStrategy_safe
#print axioms Abalone.RTI.winningStrategy_safe
#check @Abalone.RTI.winning_nonloss
#print axioms Abalone.RTI.winning_nonloss
#check @Abalone.RWhole.bases_keep_handed
#print axioms Abalone.RWhole.bases_keep_handed
#check @Abalone.RWhole.boardStrategy_safe
#print axioms Abalone.RWhole.boardStrategy_safe
#check @Abalone.RWhole.disjoint
#print axioms Abalone.RWhole.disjoint
#check @Abalone.RWhole.entry_exists
#print axioms Abalone.RWhole.entry_exists
#check @Abalone.RWhole.exists_entry_by_seven
#print axioms Abalone.RWhole.exists_entry_by_seven
#check @Abalone.RWhole.exists_own_certificate
#print axioms Abalone.RWhole.exists_own_certificate
#check @Abalone.RWhole.handoff_by_seven
#print axioms Abalone.RWhole.handoff_by_seven
#check @Abalone.RWhole.initial_live
#print axioms Abalone.RWhole.initial_live
#check @Abalone.RWhole.initial_or_handed
#print axioms Abalone.RWhole.initial_or_handed
#check @Abalone.RWhole.initial_turn
#print axioms Abalone.RWhole.initial_turn
#check @Abalone.RWhole.local_live
#print axioms Abalone.RWhole.local_live
#check @Abalone.RWhole.named_gate_choice
#print axioms Abalone.RWhole.named_gate_choice
#check @Abalone.RWhole.nonloss
#print axioms Abalone.RWhole.nonloss
#check @Abalone.RWhole.opponent_closed
#print axioms Abalone.RWhole.opponent_closed
#check @Abalone.RWhole.pending_choice
#print axioms Abalone.RWhole.pending_choice
#check @Abalone.RWhole.positive
#print axioms Abalone.RWhole.positive
#check @Abalone.RWhole.rank_initial
#print axioms Abalone.RWhole.rank_initial
#check @Abalone.RWhole.rank_local
#print axioms Abalone.RWhole.rank_local
#check @Abalone.RWhole.ranked
#print axioms Abalone.RWhole.ranked
#check @Abalone.RWhole.reach_from_base
#print axioms Abalone.RWhole.reach_from_base
#check @Abalone.RWhole.selected_spec
#print axioms Abalone.RWhole.selected_spec
#check @Abalone.RWhole.source_initial_cases
#print axioms Abalone.RWhole.source_initial_cases
#check @Abalone.RWhole.start_memory
#print axioms Abalone.RWhole.start_memory
#check @Abalone.RWhole.strategy_safe
#print axioms Abalone.RWhole.strategy_safe
#check @Abalone.REntry.reordered_implication
#print axioms Abalone.REntry.reordered_implication

-- Color relabeling, actual-memory confrontation, and ZD/S0 (2026-10-20).
#check @AbstractGame.ColorRelabel
#print axioms AbstractGame.ColorRelabel
#check @AbstractGame.ColorRelabel.swap_swap
#print axioms AbstractGame.ColorRelabel.swap_swap
#check @AbstractGame.ColorRelabel.turn_eq_iff
#print axioms AbstractGame.ColorRelabel.turn_eq_iff
#check @AbstractGame.ColorRelabel.winner_none_iff
#print axioms AbstractGame.ColorRelabel.winner_none_iff
#check @AbstractGame.ColorRelabel.winner_some_iff
#print axioms AbstractGame.ColorRelabel.winner_some_iff
#check @AbstractGame.ColorRelabel.transfer
#print axioms AbstractGame.ColorRelabel.transfer
#check @AbstractGame.ColorRelabel.reach_transfer
#print axioms AbstractGame.ColorRelabel.reach_transfer
#check @AbstractGame.ColorRelabel.reach_untransfer
#print axioms AbstractGame.ColorRelabel.reach_untransfer
#check @AbstractGame.ColorRelabel.reach_transfer_iff
#print axioms AbstractGame.ColorRelabel.reach_transfer_iff
#check @AbstractGame.ColorRelabel.safeFrom_transfer_iff
#print axioms AbstractGame.ColorRelabel.safeFrom_transfer_iff
#check @AbstractGame.ColorRelabel.nonloss_iff
#print axioms AbstractGame.ColorRelabel.nonloss_iff
#check @AbstractGame.ColorRelabel.winWithin_transfer_iff
#print axioms AbstractGame.ColorRelabel.winWithin_transfer_iff
#check @AbstractGame.ColorRelabel.transferPlay
#print axioms AbstractGame.ColorRelabel.transferPlay
#check @AbstractGame.ColorRelabel.untransferPlay
#print axioms AbstractGame.ColorRelabel.untransferPlay
#check @AbstractGame.ColorRelabel.infinitePlay_transfer_iff
#print axioms AbstractGame.ColorRelabel.infinitePlay_transfer_iff
#check @AbstractGame.ColorRelabel.winFrom_transfer_iff
#print axioms AbstractGame.ColorRelabel.winFrom_transfer_iff
#check @AbstractGame.Reach.append
#print axioms AbstractGame.Reach.append
#check @AbstractGame.SafeFrom.tail
#print axioms AbstractGame.SafeFrom.tail
#check @AbstractGame.SafeFrom.tail_nonloss
#print axioms AbstractGame.SafeFrom.tail_nonloss
#check @AbstractGame.WinFrom.tail
#print axioms AbstractGame.WinFrom.tail
#check @AbstractGame.ConfrontationPosition
#print axioms AbstractGame.ConfrontationPosition
#check @AbstractGame.ConfrontationPosition.nextState
#print axioms AbstractGame.ConfrontationPosition.nextState
#check @AbstractGame.ConfrontationPosition.next
#print axioms AbstractGame.ConfrontationPosition.next
#check @AbstractGame.ConfrontationPosition.next_legal
#print axioms AbstractGame.ConfrontationPosition.next_legal
#check @AbstractGame.ConfrontationPosition.next_follows
#print axioms AbstractGame.ConfrontationPosition.next_follows
#check @AbstractGame.ConfrontationPosition.next_follows_other
#print axioms AbstractGame.ConfrontationPosition.next_follows_other
#check @AbstractGame.confrontation
#print axioms AbstractGame.confrontation
#check @AbstractGame.confrontation_reachable
#print axioms AbstractGame.confrontation_reachable
#check @AbstractGame.SafeFrom.confrontation
#print axioms AbstractGame.SafeFrom.confrontation
#check @AbstractGame.WinFrom.not_safe_other
#print axioms AbstractGame.WinFrom.not_safe_other
#check @AbstractGame.FiniteWin.not_nonloss_other
#print axioms AbstractGame.FiniteWin.not_nonloss_other
#check @AbstractGame.Nonloss.not_finiteWin_other
#print axioms AbstractGame.Nonloss.not_finiteWin_other
#check @AbstractGame.DrawClosure.Z
#print axioms AbstractGame.DrawClosure.Z
#check @AbstractGame.DrawClosure.Boundary
#print axioms AbstractGame.DrawClosure.Boundary
#check @AbstractGame.DrawClosure.Base
#print axioms AbstractGame.DrawClosure.Base
#check @AbstractGame.DrawClosure.base_nonloss
#print axioms AbstractGame.DrawClosure.base_nonloss
#check @AbstractGame.DrawClosure.region
#print axioms AbstractGame.DrawClosure.region
#check @AbstractGame.DrawClosure.nonloss
#print axioms AbstractGame.DrawClosure.nonloss
#check @AbstractGame.DrawClosure.both_nonloss
#print axioms AbstractGame.DrawClosure.both_nonloss
#check @AbstractGame.DrawClosure.s0_chosen
#print axioms AbstractGame.DrawClosure.s0_chosen
#check @AbstractGame.DrawClosure.s0_has_z_successor
#print axioms AbstractGame.DrawClosure.s0_has_z_successor
#check @AbstractGame.DrawClosure.both_nonloss_from_current
#print axioms AbstractGame.DrawClosure.both_nonloss_from_current
#check @Abalone.ColorSwap.disjoint_swap
#print axioms Abalone.ColorSwap.disjoint_swap
#check @Abalone.ColorSwap.live_swap
#print axioms Abalone.ColorSwap.live_swap
#check @Abalone.ColorSwap.valid_swap
#print axioms Abalone.ColorSwap.valid_swap
#check @Abalone.ColorSwap.swap
#print axioms Abalone.ColorSwap.swap
#check @Abalone.ColorSwap.swap_val
#print axioms Abalone.ColorSwap.swap_val
#check @Abalone.ColorSwap.swap_involution
#print axioms Abalone.ColorSwap.swap_involution
#check @Abalone.ColorSwap.swap_turn
#print axioms Abalone.ColorSwap.swap_turn
#check @Abalone.ColorSwap.swap_winner
#print axioms Abalone.ColorSwap.swap_winner
#check @Abalone.ColorSwap.spec_live_swap
#print axioms Abalone.ColorSwap.spec_live_swap
#check @Abalone.ColorSwap.moving_swap
#print axioms Abalone.ColorSwap.moving_swap
#check @Abalone.ColorSwap.opposing_swap
#print axioms Abalone.ColorSwap.opposing_swap
#check @Abalone.ColorSwap.spec_result_swap
#print axioms Abalone.ColorSwap.spec_result_swap
#check @Abalone.ColorSwap.spec_legal_forward
#print axioms Abalone.ColorSwap.spec_legal_forward
#check @Abalone.ColorSwap.spec_legal_iff
#print axioms Abalone.ColorSwap.spec_legal_iff
#check @Abalone.ColorSwap.spec_pass_forward
#print axioms Abalone.ColorSwap.spec_pass_forward
#check @Abalone.ColorSwap.spec_pass_iff
#print axioms Abalone.ColorSwap.spec_pass_iff
#check @Abalone.ColorSwap.spec_turn_iff
#print axioms Abalone.ColorSwap.spec_turn_iff
#check @Abalone.ColorSwap.move_iff
#print axioms Abalone.ColorSwap.move_iff
#check @Abalone.RColorNonloss.colors
#print axioms Abalone.RColorNonloss.colors
#check @Abalone.RColorNonloss.nonloss_iff
#print axioms Abalone.RColorNonloss.nonloss_iff
#check @Abalone.RColorNonloss.protected_nonloss
#print axioms Abalone.RColorNonloss.protected_nonloss
-- One-ply wins: generic one-move strategy and the actual fourteen ejection patterns.
#check @AbstractGame.oneMove_winWithin
#print axioms AbstractGame.oneMoveChoice_win
#print axioms AbstractGame.oneMoveChoice_legal
#print axioms AbstractGame.oneMove_reach
#print axioms AbstractGame.oneMove_winWithin
#print axioms AbstractGame.oneMove_finiteWin
#check @AbstractGame.winWithin_one_winning_move
#print axioms AbstractGame.winWithin_one_winning_move
#print axioms AbstractGame.winWithin_one_iff
#print axioms Abalone.ImmediateWin.tripleWords_eq
#print axioms Abalone.ImmediateWin.checked_all
#print axioms Abalone.ImmediateWin.checked_family
#print axioms Abalone.ImmediateWin.checked_board
#check @Abalone.ImmediateWin.winsInOne_eq
#print axioms Abalone.ImmediateWin.winsInOne_eq
#check @Abalone.ImmediateWin.winning_move_iff
#print axioms Abalone.ImmediateWin.winning_move_iff
#check @Abalone.ImmediateWin.immediate_winWithin_one
#print axioms Abalone.ImmediateWin.immediate_winWithin_one
#print axioms Abalone.ImmediateWin.immediate_finiteWin
#print axioms Abalone.ImmediateWin.mover_winWithin_one_iff
#check @Abalone.ImmediateWin.other_not_winWithin_one
#print axioms Abalone.ImmediateWin.other_not_winWithin_one
#check @Abalone.ImmediateWin.winWithin_one_iff_player
#print axioms Abalone.ImmediateWin.winWithin_one_iff_player
#print axioms Abalone.ImmediateWin.swap_live
#check @Abalone.ImmediateWin.immediate_swap
#print axioms Abalone.ImmediateWin.immediate_swap
-- Center strategy and safe central capture: FR with the kernel rank certificate.
#print axioms Abalone.CenterWin.checked_all
#print axioms Abalone.CenterWin.center_cover
#print axioms Abalone.CenterWin.checked_board
#print axioms Abalone.CenterWin.rhoB_pos
#print axioms Abalone.CenterWin.board_facts
#print axioms Abalone.CenterWin.rankG_le_eight
#print axioms Abalone.CenterWin.conditions
#print axioms Abalone.CenterWin.terminal_winWithin
#print axioms Abalone.CenterWin.region_win
#check @Abalone.CenterWin.black_owner_to_move
#print axioms Abalone.CenterWin.black_owner_to_move
#check @Abalone.CenterWin.black_owner_waiting
#print axioms Abalone.CenterWin.black_owner_waiting
#check @Abalone.CenterWin.black_safe_entry
#print axioms Abalone.CenterWin.black_safe_entry
#print axioms Abalone.CenterWin.transfer_second
#check @Abalone.CenterWin.owner_to_move
#print axioms Abalone.CenterWin.owner_to_move
#check @Abalone.CenterWin.owner_waiting
#print axioms Abalone.CenterWin.owner_waiting
#check @Abalone.CenterWin.safe_entry
#print axioms Abalone.CenterWin.safe_entry
#check @Abalone.CenterWin.waiting_side_loses
#print axioms Abalone.CenterWin.waiting_side_loses
-- Stage 1: composition, boundary-distance levels, v1.1 named positions.
#print axioms AbstractGame.WinWithin.weaken
#print axioms AbstractGame.exists_winWithin_weaken
#print axioms AbstractGame.step_conditions
#print axioms AbstractGame.step_winWithin
#check @AbstractGame.move_winWithin
#print axioms AbstractGame.move_winWithin
#check @AbstractGame.all_moves_winWithin
#print axioms AbstractGame.all_moves_winWithin
#print axioms Abalone.StructuralWin.wb_five
#print axioms Abalone.StructuralWin.lb_six
#print axioms Abalone.StructuralWin.move_turn
#check @Abalone.StructuralWin.sound
#print axioms Abalone.StructuralWin.sound
#check @Abalone.StructuralWin.W_winWithin
#print axioms Abalone.StructuralWin.W_winWithin
#check @Abalone.StructuralWin.L_winWithin
#print axioms Abalone.StructuralWin.L_winWithin
#print axioms Abalone.StructuralWin.W_finiteWin
#print axioms Abalone.StructuralWin.L_finiteWin
#check @Abalone.StructuralWin.L_not_nonloss
#print axioms Abalone.StructuralWin.L_not_nonloss
#check @Abalone.StructuralWin.W_L_disjoint
#print axioms Abalone.StructuralWin.W_L_disjoint
#print axioms Abalone.StructuralNamed.wle_up
#print axioms Abalone.StructuralNamed.lle_up
#print axioms Abalone.StructuralNamed.wle_add
#print axioms Abalone.StructuralNamed.lle_add
#print axioms Abalone.StructuralNamed.wle_to_W
#print axioms Abalone.StructuralNamed.lle_to_L
#print axioms Abalone.StructuralNamed.f57Arrival_level
#print axioms Abalone.StructuralNamed.f57_level
#print axioms Abalone.StructuralNamed.bx7_level
#print axioms Abalone.StructuralNamed.bx2_level
#print axioms Abalone.StructuralNamed.bx3_level
#print axioms Abalone.StructuralNamed.bx4_level
#print axioms Abalone.StructuralNamed.bx6_level
#print axioms Abalone.StructuralNamed.bx1_level
#print axioms Abalone.StructuralNamed.bx5_level
#print axioms Abalone.StructuralNamed.deepLoss1_level
#print axioms Abalone.StructuralNamed.deepLoss2_level
#print axioms Abalone.StructuralNamed.deepLoss3_level
#print axioms Abalone.StructuralNamed.deepWin_level
#print axioms Abalone.StructuralNamed.bx7_lost
#print axioms Abalone.StructuralNamed.deepLoss1_lost
#print axioms Abalone.StructuralNamed.deepWin_won
#print axioms Abalone.StructuralNamed.bx1_won
-- Stage 2: level-table certificate, closure, draws, the strong solution and counts.
#print axioms Abalone.LevelCheck.le?_none
#print axioms Abalone.LevelCheck.le?_map_succ
#print axioms Abalone.LevelCheck.le?_map_succ_or
#print axioms Abalone.LevelCheck.le?_optMin
#print axioms Abalone.LevelCheck.le?_optMaxAll
#print axioms Abalone.LevelCheck.foldl_step
#print axioms Abalone.LevelCheck.le?_foldl_min
#print axioms Abalone.LevelCheck.le?_foldl_max
#print axioms Abalone.LevelCheck.wlev_dead
#print axioms Abalone.LevelCheck.llev_dead
#print axioms Abalone.LevelCheck.levels_dead
#print axioms Abalone.LevelCheck.check_facts
#check @Abalone.LevelCheck.corr
#print axioms Abalone.LevelCheck.corr
#check @Abalone.LevelCheck.checked_pos
#print axioms Abalone.LevelCheck.checked_pos
#print axioms Abalone.StrongSolution.levels
#print axioms Abalone.StrongSolution.decodeW_le
#print axioms Abalone.StrongSolution.decodeL_le
#print axioms Abalone.StrongSolution.wlev_le
#print axioms Abalone.StrongSolution.llev_le
#print axioms Abalone.StrongSolution.wle_stable
#print axioms Abalone.StrongSolution.lle_stable
#check @Abalone.StrongSolution.dn
#print axioms Abalone.StrongSolution.dn
#check @Abalone.StrongSolution.l_closure
#print axioms Abalone.StrongSolution.l_closure
#print axioms Abalone.StrongSolution.immediate_W
#print axioms Abalone.StrongSolution.boundary
#check @Abalone.StrongSolution.keep
#print axioms Abalone.StrongSolution.keep
#print axioms Abalone.StrongSolution.w_nonloss
#check @Abalone.StrongSolution.draw
#print axioms Abalone.StrongSolution.draw
#check @Abalone.StrongSolution.strong_solution
#print axioms Abalone.StrongSolution.strong_solution
#check @Abalone.StrongSolution.exclusive
#print axioms Abalone.StrongSolution.exclusive
#print axioms Abalone.StrongSolution.wlev_posOf
#print axioms Abalone.StrongSolution.llev_posOf
#print axioms Abalone.StrongSolution.isW_code
#print axioms Abalone.StrongSolution.isL_code
#print axioms Abalone.StrongSolution.allBoards_live
#print axioms Abalone.StrongSolution.code_counts
#check @Abalone.StrongSolution.counts
#print axioms Abalone.StrongSolution.counts
#print axioms Abalone.StrongSolution.triples_in_colex
#check @Abalone.StrongSolution.allBoards_cover
#print axioms Abalone.StrongSolution.allBoards_cover
#print axioms Abalone.StrongSolution.chainLt_head
#print axioms Abalone.StrongSolution.chainLt_pairwise
#print axioms Abalone.StrongSolution.index_sorted
#check @Abalone.StrongSolution.allBoards_nodup
#print axioms Abalone.StrongSolution.allBoards_nodup
-- Stage 3: strategy tails, distance-table certificate, exact optimal time and the maximum 12.
#print axioms AbstractGame.WinWithin.tail
#print axioms AbstractGame.WinWithin.step
#print axioms AbstractGame.terminal_winWithin_zero
#print axioms Abalone.DistanceCheck.foldl_stepW
#print axioms Abalone.DistanceCheck.foldl_stepL
#print axioms Abalone.DistanceCheck.W_eq
#print axioms Abalone.DistanceCheck.L_eq
#print axioms Abalone.DistanceCheck.live_of_isWb
#print axioms Abalone.DistanceCheck.live_of_isLb
#print axioms Abalone.DistanceCheck.ended_iff
#print axioms Abalone.DistanceCheck.check_W
#print axioms Abalone.DistanceCheck.check_L
#print axioms Abalone.DistanceCheck.notW_of_L
#print axioms Abalone.DistanceCheck.range_bounds
#check @Abalone.DistanceCheck.upper
#print axioms Abalone.DistanceCheck.upper
#check @Abalone.DistanceCheck.lower
#print axioms Abalone.DistanceCheck.lower
#print axioms Abalone.DistanceCheck.checked_pos
#check @Abalone.Distance.optimal_W
#print axioms Abalone.Distance.optimal_W
#check @Abalone.Distance.optimal_L
#print axioms Abalone.Distance.optimal_L
#print axioms Abalone.Distance.distance_le_twelve
#check @Abalone.Distance.win_within_twelve
#print axioms Abalone.Distance.win_within_twelve
#print axioms Abalone.Distance.roots_lost
#print axioms Abalone.Distance.roots_twelve
#check @Abalone.Distance.root_exact
#print axioms Abalone.Distance.root_exact
#print axioms Abalone.Distance.code_twelve_count
#check @Abalone.Distance.twelve_count
#print axioms Abalone.Distance.twelve_count
-- Stage 4: Lean R membership against the Python v1 R0 ∪ C, position by position.
#print axioms Abalone.RSourceCheck.checked_all
#print axioms Abalone.RSourceCheck.checked_family
#print axioms Abalone.RSourceCheck.checked_board
#check @Abalone.RSourceCheck.admitted_eq
#print axioms Abalone.RSourceCheck.admitted_eq
#print axioms Abalone.RSourceCheck.admitted_dead
#print axioms Abalone.RSourceCheck.rbit_count
#check @Abalone.RSourceCheck.source_count
#print axioms Abalone.RSourceCheck.source_count
#check @Abalone.RSourceCheck.python_r_nonloss
#print axioms Abalone.RSourceCheck.python_r_nonloss
-- After the cross-checks: the standard start cgj/adh is drawn for either side to move.
#print axioms Abalone.StartPosition.start_residual
#print axioms Abalone.StartPosition.startG_residual
#print axioms Abalone.StartPosition.startSwap_residual
#print axioms Abalone.StartPosition.startSwapG_residual
#check @Abalone.StartPosition.start_draw
#print axioms Abalone.StartPosition.start_draw
-- Board symmetry (2026-10-25): the four frames preserve the actual game; invariance and the distance-12 orbit.
#check @Abalone.BoardSymmetry.symmetry
#check @Abalone.SymmetryInvariance.dist_pos
#check @Abalone.SymmetryInvariance.twelve_iff_orbit_pos
#print axioms AbstractGame.Symmetry.map_map
#print axioms AbstractGame.Symmetry.transfer
#print axioms AbstractGame.Symmetry.reach_transfer
#print axioms AbstractGame.Symmetry.reach_untransfer
#print axioms AbstractGame.Symmetry.safeFrom_transfer_iff
#print axioms AbstractGame.Symmetry.nonloss_iff
#print axioms AbstractGame.Symmetry.winWithin_transfer_iff
#print axioms AbstractGame.Symmetry.exists_winWithin_iff
#print axioms AbstractGame.Symmetry.winFrom_transfer_iff
#print axioms AbstractGame.Symmetry.finiteWin_iff
#print axioms Abalone.BoardSymmetry.dirMap_involution
#print axioms Abalone.BoardSymmetry.dirMap_neg
#print axioms Abalone.BoardSymmetry.neg_neg
#print axioms Abalone.BoardSymmetry.coord_add
#print axioms Abalone.BoardSymmetry.step_map
#print axioms Abalone.BoardSymmetry.step_map_iff
#print axioms Abalone.BoardSymmetry.outside_map_iff
#print axioms Abalone.BoardSymmetry.unit_map
#print axioms Abalone.BoardSymmetry.axis_map
#print axioms Abalone.BoardSymmetry.inline_map
#print axioms Abalone.BoardSymmetry.inline_neg_iff
#print axioms Abalone.BoardSymmetry.step_neg
#print axioms Abalone.BoardSymmetry.has_transform
#print axioms Abalone.BoardSymmetry.mem_map_frame
#print axioms Abalone.BoardSymmetry.advance_map
#print axioms Abalone.BoardSymmetry.translate_map
#print axioms Abalone.BoardSymmetry.run_map
#print axioms Abalone.BoardSymmetry.transport_map
#print axioms Abalone.BoardSymmetry.entries_map
#print axioms Abalone.BoardSymmetry.allOwn_map
#print axioms Abalone.BoardSymmetry.vacant_map
#print axioms Abalone.BoardSymmetry.rearrange_map
#print axioms Abalone.BoardSymmetry.endpointFree_map
#print axioms Abalone.BoardSymmetry.push_map
#print axioms Abalone.BoardSymmetry.action_map
#print axioms Abalone.BoardSymmetry.translate_append
#print axioms Abalone.BoardSymmetry.translate_reverse
#print axioms Abalone.BoardSymmetry.entries_reverse
#print axioms Abalone.BoardSymmetry.action_reverse
#print axioms Abalone.BoardSymmetry.mem_all
#print axioms Abalone.BoardSymmetry.count_transform
#print axioms Abalone.BoardSymmetry.live_map
#print axioms Abalone.BoardSymmetry.moving_transform
#print axioms Abalone.BoardSymmetry.opposing_transform
#print axioms Abalone.BoardSymmetry.result_map
#print axioms Abalone.BoardSymmetry.legal_map
#print axioms Abalone.BoardSymmetry.legal_iff
#print axioms Abalone.BoardSymmetry.pass_map
#print axioms Abalone.BoardSymmetry.turn_iff
#print axioms Abalone.BoardSymmetry.rcount_transform
#print axioms Abalone.BoardSymmetry.disjoint_transform
#print axioms Abalone.BoardSymmetry.valid_transform
#print axioms Abalone.BoardSymmetry.boardWinner_transform
#print axioms Abalone.BoardSymmetry.pos_val
#print axioms Abalone.BoardSymmetry.symmetry
#print axioms Abalone.SymmetryInvariance.nonloss_of_finiteWin
#print axioms Abalone.SymmetryInvariance.W_iff
#print axioms Abalone.SymmetryInvariance.L_iff
#print axioms Abalone.SymmetryInvariance.live_pos
#print axioms Abalone.SymmetryInvariance.W_pos
#print axioms Abalone.SymmetryInvariance.L_pos
#print axioms Abalone.SymmetryInvariance.nat_eq_of_le_iff
#print axioms Abalone.SymmetryInvariance.dist_pos
#print axioms Abalone.SymmetryInvariance.finiteWin_swap_iff
#print axioms Abalone.SymmetryInvariance.winWithin_swap_iff
#print axioms Abalone.SymmetryInvariance.live_swap
#print axioms Abalone.SymmetryInvariance.W_swap
#print axioms Abalone.SymmetryInvariance.L_swap
#print axioms Abalone.SymmetryInvariance.dist_swap
#print axioms Abalone.SymmetryInvariance.rootBoards_nodup
#print axioms Abalone.SymmetryInvariance.rootBoards_length
#print axioms Abalone.SymmetryInvariance.image_facts
#print axioms Abalone.SymmetryInvariance.isL_val
#print axioms Abalone.SymmetryInvariance.orbit_facts
#print axioms Abalone.SymmetryInvariance.twelve_iff_orbit
#print axioms Abalone.SymmetryInvariance.twelve_iff_orbit_pos
-- Eight board images shared by the representative certificates (2026-10-27): representatives, orbit argument, successor correspondence.
#check @Abalone.BoardImages.exists_canonical8
#check @Abalone.BoardImages.invariant_of_orbits
#print axioms Abalone.BoardImages.frame_mem
#print axioms Abalone.BoardImages.best_min
#print axioms Abalone.BoardImages.exists_canonical
#print axioms Abalone.BoardImages.exists_canonical8
#print axioms Abalone.BoardImages.img_comp
#print axioms Abalone.BoardImages.compose_self
#print axioms Abalone.BoardImages.img_self
#print axioms Abalone.BoardImages.img_mem
#print axioms Abalone.BoardImages.live_img
#print axioms Abalone.BoardImages.orbit_eq
#print axioms Abalone.BoardImages.invariant_of_orbits
#print axioms Abalone.BoardImages.member_candidates
#print axioms Abalone.BoardImages.winner_pos
#print axioms Abalone.BoardImages.pos_pos
#print axioms Abalone.BoardImages.mem_successors_pos
#print axioms Abalone.BoardImages.any_pos
#print axioms Abalone.BoardImages.all_pos
#print axioms Abalone.BoardImages.winner_swap_none
#print axioms Abalone.BoardImages.mem_successors_swap
#print axioms Abalone.BoardImages.any_swap
#print axioms Abalone.BoardImages.all_swap
#print axioms Abalone.BoardImages.wlev_pos
#print axioms Abalone.BoardImages.llev_pos
#print axioms Abalone.BoardImages.wlev_swap
#print axioms Abalone.BoardImages.llev_swap
#print axioms Abalone.BoardImages.tripleWords_eq
-- Distance certificate on eight-image representatives (2026-10-26/27): table and checkPos symmetry under the board symmetries and the color swap, orbit-checked representative families.
#check @Abalone.DistanceSymmetry.checkPos_pos
#check @Abalone.DistanceSymmetry.checkPos_swap
#check @Abalone.DistanceSymmetry.table_of_orbits
#check @Abalone.DistanceSymmetry.checked_pos8
#print axioms Abalone.DistanceSymmetry.codeSym_of
#print axioms Abalone.DistanceSymmetry.live_of_isLb
#print axioms Abalone.DistanceSymmetry.live_of_isWb
#print axioms Abalone.DistanceSymmetry.dist_pos
#print axioms Abalone.DistanceSymmetry.ended_pos
#print axioms Abalone.DistanceSymmetry.isWb_pos
#print axioms Abalone.DistanceSymmetry.isLb_pos
#print axioms Abalone.DistanceSymmetry.goodW_pos
#print axioms Abalone.DistanceSymmetry.okW_pos
#print axioms Abalone.DistanceSymmetry.goodL_pos
#print axioms Abalone.DistanceSymmetry.okL_pos
#print axioms Abalone.DistanceSymmetry.foldW
#print axioms Abalone.DistanceSymmetry.foldL
#print axioms Abalone.DistanceSymmetry.checkPos_pos
#print axioms Abalone.DistanceSymmetry.codeSwap_of
#print axioms Abalone.DistanceSymmetry.table_of_orbits
#print axioms Abalone.DistanceSymmetry.ended_swap
#print axioms Abalone.DistanceSymmetry.isWb_swap
#print axioms Abalone.DistanceSymmetry.isLb_swap
#print axioms Abalone.DistanceSymmetry.dist_swap
#print axioms Abalone.DistanceSymmetry.goodW_swap
#print axioms Abalone.DistanceSymmetry.okW_swap
#print axioms Abalone.DistanceSymmetry.goodL_swap
#print axioms Abalone.DistanceSymmetry.okL_swap
#print axioms Abalone.DistanceSymmetry.checkPos_swap
#print axioms Abalone.DistanceSymmetry.orb_abc
#print axioms Abalone.DistanceSymmetry.orb_abd
#print axioms Abalone.DistanceSymmetry.orb_abe
#print axioms Abalone.DistanceSymmetry.orb_abf
#print axioms Abalone.DistanceSymmetry.orb_abg
#print axioms Abalone.DistanceSymmetry.orb_abh
#print axioms Abalone.DistanceSymmetry.orb_abi
#print axioms Abalone.DistanceSymmetry.orb_abj
#print axioms Abalone.DistanceSymmetry.orb_acd
#print axioms Abalone.DistanceSymmetry.orb_ace
#print axioms Abalone.DistanceSymmetry.orb_acf
#print axioms Abalone.DistanceSymmetry.orb_acg
#print axioms Abalone.DistanceSymmetry.orb_ach
#print axioms Abalone.DistanceSymmetry.orb_aci
#print axioms Abalone.DistanceSymmetry.orb_acj
#print axioms Abalone.DistanceSymmetry.orb_ade
#print axioms Abalone.DistanceSymmetry.orb_adf
#print axioms Abalone.DistanceSymmetry.orb_adg
#print axioms Abalone.DistanceSymmetry.orb_adh
#print axioms Abalone.DistanceSymmetry.orb_adi
#print axioms Abalone.DistanceSymmetry.orb_adj
#print axioms Abalone.DistanceSymmetry.orb_aef
#print axioms Abalone.DistanceSymmetry.orb_aeg
#print axioms Abalone.DistanceSymmetry.orb_aeh
#print axioms Abalone.DistanceSymmetry.orb_aei
#print axioms Abalone.DistanceSymmetry.orb_aej
#print axioms Abalone.DistanceSymmetry.orb_afg
#print axioms Abalone.DistanceSymmetry.orb_afh
#print axioms Abalone.DistanceSymmetry.orb_afi
#print axioms Abalone.DistanceSymmetry.orb_afj
#print axioms Abalone.DistanceSymmetry.orb_agh
#print axioms Abalone.DistanceSymmetry.orb_agi
#print axioms Abalone.DistanceSymmetry.orb_agj
#print axioms Abalone.DistanceSymmetry.orb_ahi
#print axioms Abalone.DistanceSymmetry.orb_ahj
#print axioms Abalone.DistanceSymmetry.orb_aij
#print axioms Abalone.DistanceSymmetry.orb_bcd
#print axioms Abalone.DistanceSymmetry.orb_bce
#print axioms Abalone.DistanceSymmetry.orb_bcf
#print axioms Abalone.DistanceSymmetry.orb_bcg
#print axioms Abalone.DistanceSymmetry.orb_bch
#print axioms Abalone.DistanceSymmetry.orb_bci
#print axioms Abalone.DistanceSymmetry.orb_bcj
#print axioms Abalone.DistanceSymmetry.orb_bde
#print axioms Abalone.DistanceSymmetry.orb_bdf
#print axioms Abalone.DistanceSymmetry.orb_bdg
#print axioms Abalone.DistanceSymmetry.orb_bdh
#print axioms Abalone.DistanceSymmetry.orb_bdi
#print axioms Abalone.DistanceSymmetry.orb_bdj
#print axioms Abalone.DistanceSymmetry.orb_bef
#print axioms Abalone.DistanceSymmetry.orb_beg
#print axioms Abalone.DistanceSymmetry.orb_beh
#print axioms Abalone.DistanceSymmetry.orb_bei
#print axioms Abalone.DistanceSymmetry.orb_bej
#print axioms Abalone.DistanceSymmetry.orb_bfg
#print axioms Abalone.DistanceSymmetry.orb_bfh
#print axioms Abalone.DistanceSymmetry.orb_bfi
#print axioms Abalone.DistanceSymmetry.orb_bfj
#print axioms Abalone.DistanceSymmetry.orb_bgh
#print axioms Abalone.DistanceSymmetry.orb_bgi
#print axioms Abalone.DistanceSymmetry.orb_bgj
#print axioms Abalone.DistanceSymmetry.orb_bhi
#print axioms Abalone.DistanceSymmetry.orb_bhj
#print axioms Abalone.DistanceSymmetry.orb_bij
#print axioms Abalone.DistanceSymmetry.orb_cde
#print axioms Abalone.DistanceSymmetry.orb_cdf
#print axioms Abalone.DistanceSymmetry.orb_cdg
#print axioms Abalone.DistanceSymmetry.orb_cdh
#print axioms Abalone.DistanceSymmetry.orb_cdi
#print axioms Abalone.DistanceSymmetry.orb_cdj
#print axioms Abalone.DistanceSymmetry.orb_cef
#print axioms Abalone.DistanceSymmetry.orb_ceg
#print axioms Abalone.DistanceSymmetry.orb_ceh
#print axioms Abalone.DistanceSymmetry.orb_cei
#print axioms Abalone.DistanceSymmetry.orb_cej
#print axioms Abalone.DistanceSymmetry.orb_cfg
#print axioms Abalone.DistanceSymmetry.orb_cfh
#print axioms Abalone.DistanceSymmetry.orb_cfi
#print axioms Abalone.DistanceSymmetry.orb_cfj
#print axioms Abalone.DistanceSymmetry.orb_cgh
#print axioms Abalone.DistanceSymmetry.orb_cgi
#print axioms Abalone.DistanceSymmetry.orb_cgj
#print axioms Abalone.DistanceSymmetry.orb_chi
#print axioms Abalone.DistanceSymmetry.orb_chj
#print axioms Abalone.DistanceSymmetry.orb_cij
#print axioms Abalone.DistanceSymmetry.orb_def
#print axioms Abalone.DistanceSymmetry.orb_deg
#print axioms Abalone.DistanceSymmetry.orb_deh
#print axioms Abalone.DistanceSymmetry.orb_dei
#print axioms Abalone.DistanceSymmetry.orb_dej
#print axioms Abalone.DistanceSymmetry.orb_dfg
#print axioms Abalone.DistanceSymmetry.orb_dfh
#print axioms Abalone.DistanceSymmetry.orb_dfi
#print axioms Abalone.DistanceSymmetry.orb_dfj
#print axioms Abalone.DistanceSymmetry.orb_dgh
#print axioms Abalone.DistanceSymmetry.orb_dgi
#print axioms Abalone.DistanceSymmetry.orb_dgj
#print axioms Abalone.DistanceSymmetry.orb_dhi
#print axioms Abalone.DistanceSymmetry.orb_dhj
#print axioms Abalone.DistanceSymmetry.orb_dij
#print axioms Abalone.DistanceSymmetry.orb_efg
#print axioms Abalone.DistanceSymmetry.orb_efh
#print axioms Abalone.DistanceSymmetry.orb_efi
#print axioms Abalone.DistanceSymmetry.orb_efj
#print axioms Abalone.DistanceSymmetry.orb_egh
#print axioms Abalone.DistanceSymmetry.orb_egi
#print axioms Abalone.DistanceSymmetry.orb_egj
#print axioms Abalone.DistanceSymmetry.orb_ehi
#print axioms Abalone.DistanceSymmetry.orb_ehj
#print axioms Abalone.DistanceSymmetry.orb_eij
#print axioms Abalone.DistanceSymmetry.orb_fgh
#print axioms Abalone.DistanceSymmetry.orb_fgi
#print axioms Abalone.DistanceSymmetry.orb_fgj
#print axioms Abalone.DistanceSymmetry.orb_fhi
#print axioms Abalone.DistanceSymmetry.orb_fhj
#print axioms Abalone.DistanceSymmetry.orb_fij
#print axioms Abalone.DistanceSymmetry.orb_ghi
#print axioms Abalone.DistanceSymmetry.orb_ghj
#print axioms Abalone.DistanceSymmetry.orb_gij
#print axioms Abalone.DistanceSymmetry.orb_hij
#print axioms Abalone.DistanceSymmetry.orb_all
#print axioms Abalone.DistanceSymmetry.orb_family
#print axioms Abalone.DistanceSymmetry.repCheckO_live
#print axioms Abalone.DistanceSymmetry.tableSymO
#print axioms Abalone.DistanceSymmetry.tableSwapO
#print axioms Abalone.DistanceSymmetry.checked_canonical8
#print axioms Abalone.DistanceSymmetry.checked_pos8
-- Level-table certificate on eight-image representatives (2026-10-27): level checkPos symmetry, orbit-checked keys, the check on every live position.
#check @Abalone.LevelSymmetry.checkPos_pos
#check @Abalone.LevelSymmetry.checkPos_swap
#check @Abalone.LevelSymmetry.keyInv
#check @Abalone.LevelSymmetry.checked_pos
#print axioms Abalone.LevelSymmetry.img_false
#print axioms Abalone.LevelSymmetry.img_swap
#print axioms Abalone.LevelSymmetry.codeSym_of
#print axioms Abalone.LevelSymmetry.codeSwap_of
#print axioms Abalone.LevelSymmetry.wle_zero
#print axioms Abalone.LevelSymmetry.lle_zero
#print axioms Abalone.LevelSymmetry.wle0_pos
#print axioms Abalone.LevelSymmetry.lle0_pos
#print axioms Abalone.LevelSymmetry.wle0_swap
#print axioms Abalone.LevelSymmetry.lle0_swap
#print axioms Abalone.LevelSymmetry.minFold_spec
#print axioms Abalone.LevelSymmetry.minFold_congr
#print axioms Abalone.LevelSymmetry.maxFold_spec
#print axioms Abalone.LevelSymmetry.maxFold_congr
#print axioms Abalone.LevelSymmetry.agg_split
#print axioms Abalone.LevelSymmetry.agg_eq
#print axioms Abalone.LevelSymmetry.values_pos
#print axioms Abalone.LevelSymmetry.values_swap
#print axioms Abalone.LevelSymmetry.checkPos_pos
#print axioms Abalone.LevelSymmetry.checkPos_swap
#print axioms Abalone.LevelSymmetry.lrep_abc
#print axioms Abalone.LevelSymmetry.lrep_abd
#print axioms Abalone.LevelSymmetry.lrep_abe
#print axioms Abalone.LevelSymmetry.lrep_abf
#print axioms Abalone.LevelSymmetry.lrep_abg
#print axioms Abalone.LevelSymmetry.lrep_abh
#print axioms Abalone.LevelSymmetry.lrep_abi
#print axioms Abalone.LevelSymmetry.lrep_abj
#print axioms Abalone.LevelSymmetry.lrep_acd
#print axioms Abalone.LevelSymmetry.lrep_ace
#print axioms Abalone.LevelSymmetry.lrep_acf
#print axioms Abalone.LevelSymmetry.lrep_acg
#print axioms Abalone.LevelSymmetry.lrep_ach
#print axioms Abalone.LevelSymmetry.lrep_aci
#print axioms Abalone.LevelSymmetry.lrep_acj
#print axioms Abalone.LevelSymmetry.lrep_ade
#print axioms Abalone.LevelSymmetry.lrep_adf
#print axioms Abalone.LevelSymmetry.lrep_adg
#print axioms Abalone.LevelSymmetry.lrep_adh
#print axioms Abalone.LevelSymmetry.lrep_adi
#print axioms Abalone.LevelSymmetry.lrep_adj
#print axioms Abalone.LevelSymmetry.lrep_aef
#print axioms Abalone.LevelSymmetry.lrep_aeg
#print axioms Abalone.LevelSymmetry.lrep_aeh
#print axioms Abalone.LevelSymmetry.lrep_aei
#print axioms Abalone.LevelSymmetry.lrep_aej
#print axioms Abalone.LevelSymmetry.lrep_afg
#print axioms Abalone.LevelSymmetry.lrep_afh
#print axioms Abalone.LevelSymmetry.lrep_afi
#print axioms Abalone.LevelSymmetry.lrep_afj
#print axioms Abalone.LevelSymmetry.lrep_agh
#print axioms Abalone.LevelSymmetry.lrep_agi
#print axioms Abalone.LevelSymmetry.lrep_agj
#print axioms Abalone.LevelSymmetry.lrep_ahi
#print axioms Abalone.LevelSymmetry.lrep_ahj
#print axioms Abalone.LevelSymmetry.lrep_aij
#print axioms Abalone.LevelSymmetry.lrep_bcd
#print axioms Abalone.LevelSymmetry.lrep_bce
#print axioms Abalone.LevelSymmetry.lrep_bcf
#print axioms Abalone.LevelSymmetry.lrep_bcg
#print axioms Abalone.LevelSymmetry.lrep_bch
#print axioms Abalone.LevelSymmetry.lrep_bci
#print axioms Abalone.LevelSymmetry.lrep_bcj
#print axioms Abalone.LevelSymmetry.lrep_bde
#print axioms Abalone.LevelSymmetry.lrep_bdf
#print axioms Abalone.LevelSymmetry.lrep_bdg
#print axioms Abalone.LevelSymmetry.lrep_bdh
#print axioms Abalone.LevelSymmetry.lrep_bdi
#print axioms Abalone.LevelSymmetry.lrep_bdj
#print axioms Abalone.LevelSymmetry.lrep_bef
#print axioms Abalone.LevelSymmetry.lrep_beg
#print axioms Abalone.LevelSymmetry.lrep_beh
#print axioms Abalone.LevelSymmetry.lrep_bei
#print axioms Abalone.LevelSymmetry.lrep_bej
#print axioms Abalone.LevelSymmetry.lrep_bfg
#print axioms Abalone.LevelSymmetry.lrep_bfh
#print axioms Abalone.LevelSymmetry.lrep_bfi
#print axioms Abalone.LevelSymmetry.lrep_bfj
#print axioms Abalone.LevelSymmetry.lrep_bgh
#print axioms Abalone.LevelSymmetry.lrep_bgi
#print axioms Abalone.LevelSymmetry.lrep_bgj
#print axioms Abalone.LevelSymmetry.lrep_bhi
#print axioms Abalone.LevelSymmetry.lrep_bhj
#print axioms Abalone.LevelSymmetry.lrep_bij
#print axioms Abalone.LevelSymmetry.lrep_cde
#print axioms Abalone.LevelSymmetry.lrep_cdf
#print axioms Abalone.LevelSymmetry.lrep_cdg
#print axioms Abalone.LevelSymmetry.lrep_cdh
#print axioms Abalone.LevelSymmetry.lrep_cdi
#print axioms Abalone.LevelSymmetry.lrep_cdj
#print axioms Abalone.LevelSymmetry.lrep_cef
#print axioms Abalone.LevelSymmetry.lrep_ceg
#print axioms Abalone.LevelSymmetry.lrep_ceh
#print axioms Abalone.LevelSymmetry.lrep_cei
#print axioms Abalone.LevelSymmetry.lrep_cej
#print axioms Abalone.LevelSymmetry.lrep_cfg
#print axioms Abalone.LevelSymmetry.lrep_cfh
#print axioms Abalone.LevelSymmetry.lrep_cfi
#print axioms Abalone.LevelSymmetry.lrep_cfj
#print axioms Abalone.LevelSymmetry.lrep_cgh
#print axioms Abalone.LevelSymmetry.lrep_cgi
#print axioms Abalone.LevelSymmetry.lrep_cgj
#print axioms Abalone.LevelSymmetry.lrep_chi
#print axioms Abalone.LevelSymmetry.lrep_chj
#print axioms Abalone.LevelSymmetry.lrep_cij
#print axioms Abalone.LevelSymmetry.lrep_def
#print axioms Abalone.LevelSymmetry.lrep_deg
#print axioms Abalone.LevelSymmetry.lrep_deh
#print axioms Abalone.LevelSymmetry.lrep_dei
#print axioms Abalone.LevelSymmetry.lrep_dej
#print axioms Abalone.LevelSymmetry.lrep_dfg
#print axioms Abalone.LevelSymmetry.lrep_dfh
#print axioms Abalone.LevelSymmetry.lrep_dfi
#print axioms Abalone.LevelSymmetry.lrep_dfj
#print axioms Abalone.LevelSymmetry.lrep_dgh
#print axioms Abalone.LevelSymmetry.lrep_dgi
#print axioms Abalone.LevelSymmetry.lrep_dgj
#print axioms Abalone.LevelSymmetry.lrep_dhi
#print axioms Abalone.LevelSymmetry.lrep_dhj
#print axioms Abalone.LevelSymmetry.lrep_dij
#print axioms Abalone.LevelSymmetry.lrep_efg
#print axioms Abalone.LevelSymmetry.lrep_efh
#print axioms Abalone.LevelSymmetry.lrep_efi
#print axioms Abalone.LevelSymmetry.lrep_efj
#print axioms Abalone.LevelSymmetry.lrep_egh
#print axioms Abalone.LevelSymmetry.lrep_egi
#print axioms Abalone.LevelSymmetry.lrep_egj
#print axioms Abalone.LevelSymmetry.lrep_ehi
#print axioms Abalone.LevelSymmetry.lrep_ehj
#print axioms Abalone.LevelSymmetry.lrep_eij
#print axioms Abalone.LevelSymmetry.lrep_fgh
#print axioms Abalone.LevelSymmetry.lrep_fgi
#print axioms Abalone.LevelSymmetry.lrep_fgj
#print axioms Abalone.LevelSymmetry.lrep_fhi
#print axioms Abalone.LevelSymmetry.lrep_fhj
#print axioms Abalone.LevelSymmetry.lrep_fij
#print axioms Abalone.LevelSymmetry.lrep_ghi
#print axioms Abalone.LevelSymmetry.lrep_ghj
#print axioms Abalone.LevelSymmetry.lrep_gij
#print axioms Abalone.LevelSymmetry.lrep_hij
#print axioms Abalone.LevelSymmetry.lrep_all
#print axioms Abalone.LevelSymmetry.lrep_family
#print axioms Abalone.LevelSymmetry.repCheckL_live
#print axioms Abalone.LevelSymmetry.keyInv
#print axioms Abalone.LevelSymmetry.checked_canonical
#print axioms Abalone.LevelSymmetry.checked_pos
-- Lean files generated from the human tables and the upper-bound claims (2026-11-01): appendix C, DL, DB-G conclusion without the distance certificate.
#check @Abalone.CenterLowerMap.bef_no_three
#check @Abalone.DistanceLowerMap.h01_no_eleven
#check @Abalone.StructuralDistanceMap.upper_W
#check @Abalone.StructuralDistanceMap.upper_L
#print axioms Abalone.CenterLowerMap.not_won_of_ended
#print axioms Abalone.CenterLowerMap.not_one
#print axioms Abalone.CenterLowerMap.not_within
#print axioms Abalone.CenterLowerMap.good1_bad
#print axioms Abalone.CenterLowerMap.good3_bad
#print axioms Abalone.CenterLowerMap.bef_covered
#print axioms Abalone.CenterLowerMap.efg_covered
#print axioms Abalone.CenterLowerMap.bef_no_three
#print axioms Abalone.CenterLowerMap.efg_no_five
-- Why ab→bc suffices in two tables of appendix C (2026-11-10): the ejecting pairs against Gray on b, c, i and b, c, f.
#print axioms Abalone.CenterLowerPairs.scan_i
#print axioms Abalone.CenterLowerPairs.scan_f
#print axioms Abalone.CenterLowerPairs.of_scan
#print axioms Abalone.CenterLowerPairs.bci_noExit
#print axioms Abalone.CenterLowerPairs.bcf_noExit
#print axioms Abalone.CenterLowerPairs.abi_rule
#print axioms Abalone.CenterLowerPairs.abf_rule
#print axioms Abalone.CenterLowerPairs.good_of_answered
#print axioms Abalone.CenterLowerPairs.abi_good
#print axioms Abalone.CenterLowerPairs.abf_good
-- Black's immediate exit as edge lines, and the no-exit rows of the 3-ply tables of appendix C (2026-11-10)
#print axioms Abalone.CenterLowerLines.edgeLines_geom
#print axioms Abalone.CenterLowerLines.parts
#print axioms Abalone.CenterLowerLines.part0
#print axioms Abalone.CenterLowerLines.part1
#print axioms Abalone.CenterLowerLines.part2
#print axioms Abalone.CenterLowerLines.part3
#print axioms Abalone.CenterLowerLines.part4
#print axioms Abalone.CenterLowerLines.part5
#print axioms Abalone.CenterLowerLines.part6
#print axioms Abalone.CenterLowerLines.part7
#print axioms Abalone.CenterLowerLines.part8
#print axioms Abalone.CenterLowerLines.part9
#print axioms Abalone.CenterLowerLines.all_rows
#print axioms Abalone.CenterLowerLines.noExit_iff
#print axioms Abalone.CenterLowerLines.safe_iff
#print axioms Abalone.CenterLowerLines.safe_clear
#print axioms Abalone.CenterLowerLines.safe_noExit
#print axioms Abalone.CenterLowerLines.rows_clear
#print axioms Abalone.CenterLowerLines.row_good
#print axioms Abalone.CenterLowerLines.pairs_are_lines
-- The floor of the distance lower map as the same edge lines (2026-11-11)
#print axioms Abalone.DistanceLowerLines.noExit_eq
#print axioms Abalone.DistanceLowerLines.noExit_iff
#print axioms Abalone.DistanceLowerLines.no_two
#print axioms Abalone.DistanceLowerLines.same_rows
#print axioms Abalone.DistanceLowerLines.rows_clear
#print axioms Abalone.DistanceLowerLines.row_good
-- Gray's replies by the dodge rule and search, without reply tables (2026-11-12)
#print axioms Abalone.LowerDodge.steps_geom
#print axioms Abalone.LowerDodge.jumps_geom
#print axioms Abalone.LowerDodge.part0
#print axioms Abalone.LowerDodge.part1
#print axioms Abalone.LowerDodge.part2
#print axioms Abalone.LowerDodge.part3
#print axioms Abalone.LowerDodge.part4
#print axioms Abalone.LowerDodge.part5
#print axioms Abalone.LowerDodge.part6
#print axioms Abalone.LowerDodge.part7
#print axioms Abalone.LowerDodge.part8
#print axioms Abalone.LowerDodge.part9
#print axioms Abalone.LowerDodge.all_rows
#print axioms Abalone.LowerDodge.dodge_iff
#print axioms Abalone.LowerDodge.gray_reply
#print axioms Abalone.LowerDodge.black_move
#print axioms Abalone.LowerDodge.holds_no_three
#print axioms Abalone.LowerDodge.safeB_sound
#print axioms Abalone.LowerDodge.bef_safe
#print axioms Abalone.LowerDodge.efg_safe
#print axioms Abalone.LowerDodge.bef_no_four
#print axioms Abalone.LowerDodge.efg_no_six
#print axioms Abalone.LowerDodge.bef_no_three
#print axioms Abalone.LowerDodge.efg_no_five
#print axioms Abalone.LowerDodge.not_fork_holds
#print axioms Abalone.LowerDodge.safeG_sound
#print axioms Abalone.LowerDodge.safeB_step
#print axioms Abalone.LowerDodge.all_of_pieces
#print axioms Abalone.LowerDodge.h05_len
#print axioms Abalone.LowerDodge.h04_len
#print axioms Abalone.LowerDodge.h05_0
#print axioms Abalone.LowerDodge.h05_1
#print axioms Abalone.LowerDodge.h05_2
#print axioms Abalone.LowerDodge.h05_3
#print axioms Abalone.LowerDodge.h04_0
#print axioms Abalone.LowerDodge.h04_1
#print axioms Abalone.LowerDodge.h04_2
#print axioms Abalone.LowerDodge.h04_3
#print axioms Abalone.LowerDodge.h04_4
#print axioms Abalone.LowerDodge.h05_safe
#print axioms Abalone.LowerDodge.h04_safe
#print axioms Abalone.LowerDodge.h05_no_ten
#print axioms Abalone.LowerDodge.h04_no_ten
#print axioms Abalone.LowerDodge.root_of
#print axioms Abalone.LowerDodge.h01_no_eleven
#print axioms Abalone.LowerDodge.h02_no_eleven
#print axioms Abalone.LowerDodge.h03_no_eleven
#print axioms Abalone.DistanceLowerMap.NoWin.zero
#print axioms Abalone.DistanceLowerMap.NoWin.down
#print axioms Abalone.DistanceLowerMap.NoWin.frame
#print axioms Abalone.DistanceLowerMap.NoWin.swap
#print axioms Abalone.DistanceLowerMap.NoWin.loser
#print axioms Abalone.DistanceLowerMap.NoWin.winner
#print axioms Abalone.DistanceLowerMap.L_isSome
#print axioms Abalone.DistanceLowerMap.NoWin.not_lost
#print axioms Abalone.DistanceLowerMap.not_won_of_ended
#print axioms Abalone.DistanceLowerMap.not_two
#print axioms Abalone.DistanceLowerMap.not_within
#print axioms Abalone.DistanceLowerMap.good2_bad
#print axioms Abalone.DistanceLowerMap.good4_bad
#print axioms Abalone.DistanceLowerMap.bef_covered
#print axioms Abalone.DistanceLowerMap.efg_covered
#print axioms Abalone.DistanceLowerMap.bef_no_four
#print axioms Abalone.DistanceLowerMap.efg_no_six
#print axioms Abalone.DistanceLowerMap.ref_claim
#print axioms Abalone.DistanceLowerMap.step_claim
#print axioms Abalone.DistanceLowerMap.rows_claim
#print axioms Abalone.DistanceLowerMap.rows_ok
#print axioms Abalone.DistanceLowerMap.claims
#print axioms Abalone.DistanceLowerMap.h01_no_eleven
#print axioms Abalone.DistanceLowerMap.h02_no_eleven
#print axioms Abalone.DistanceLowerMap.h03_no_eleven
#print axioms Abalone.StructuralDistanceMap.won_up
#print axioms Abalone.StructuralDistanceMap.won_frame
#print axioms Abalone.StructuralDistanceMap.won_swap
#print axioms Abalone.StructuralDistanceMap.sound_ok
#print axioms Abalone.StructuralDistanceMap.reached_won
#print axioms Abalone.StructuralDistanceMap.claims_hold
#print axioms Abalone.StructuralDistanceMap.claims_ok
#print axioms Abalone.StructuralDistanceMap.hold
#print axioms Abalone.StructuralDistanceMap.deep_ok
#print axioms Abalone.StructuralDistanceMap.covered_won
#print axioms Abalone.StructuralDistanceMap.level_le
#print axioms Abalone.StructuralDistanceMap.upper_W
#print axioms Abalone.StructuralDistanceMap.upper_L
#print axioms Abalone.StructuralDistanceMap.n_Qstar
#print axioms Abalone.StructuralDistanceMap.n_Xstar
#print axioms Abalone.StructuralDistanceMap.n_H_W
#print axioms Abalone.StructuralDistanceMap.n_H_L1
#print axioms Abalone.StructuralDistanceMap.n_H_L2
#print axioms Abalone.StructuralDistanceMap.n_H_L3
-- The maximum 12 as one theorem, without the distance certificate (2026-11-02).
#check @Abalone.MaximumTwelve.maximum_twelve
#print axioms Abalone.MaximumTwelve.winner_unique
#print axioms Abalone.MaximumTwelve.all_wins_within_twelve
#print axioms Abalone.MaximumTwelve.root1_lost
#print axioms Abalone.MaximumTwelve.root2_lost
#print axioms Abalone.MaximumTwelve.root3_lost
#print axioms Abalone.MaximumTwelve.root_exact
#print axioms Abalone.MaximumTwelve.twelve_needed
#print axioms Abalone.MaximumTwelve.maximum_twelve
-- The DB-G chapter: its costs, lemmas, class budgets and pre-image tables (2026-11-02).
#check @Abalone.StructuralChapter.slow_c1
#check @Abalone.StructuralChapter.q8
#check @Abalone.StructuralChapter.w9
#check @Abalone.StructuralChapter.ordinary_route
#check @Abalone.StructuralChapter.dbg_W
#check @Abalone.StructuralChapter.dbg_L
#check @Abalone.StructuralChapter.n_deep_pre
#print axioms Abalone.StructuralChapter.fam_abc
#print axioms Abalone.StructuralChapter.fam_abd
#print axioms Abalone.StructuralChapter.fam_abe
#print axioms Abalone.StructuralChapter.fam_abf
#print axioms Abalone.StructuralChapter.fam_abg
#print axioms Abalone.StructuralChapter.fam_abh
#print axioms Abalone.StructuralChapter.fam_abi
#print axioms Abalone.StructuralChapter.fam_abj
#print axioms Abalone.StructuralChapter.fam_acd
#print axioms Abalone.StructuralChapter.fam_ace
#print axioms Abalone.StructuralChapter.fam_acf
#print axioms Abalone.StructuralChapter.fam_acg
#print axioms Abalone.StructuralChapter.fam_ach
#print axioms Abalone.StructuralChapter.fam_aci
#print axioms Abalone.StructuralChapter.fam_acj
#print axioms Abalone.StructuralChapter.fam_ade
#print axioms Abalone.StructuralChapter.fam_adf
#print axioms Abalone.StructuralChapter.fam_adg
#print axioms Abalone.StructuralChapter.fam_adh
#print axioms Abalone.StructuralChapter.fam_adi
#print axioms Abalone.StructuralChapter.fam_adj
#print axioms Abalone.StructuralChapter.fam_aef
#print axioms Abalone.StructuralChapter.fam_aeg
#print axioms Abalone.StructuralChapter.fam_aeh
#print axioms Abalone.StructuralChapter.fam_aei
#print axioms Abalone.StructuralChapter.fam_aej
#print axioms Abalone.StructuralChapter.fam_afg
#print axioms Abalone.StructuralChapter.fam_afh
#print axioms Abalone.StructuralChapter.fam_afi
#print axioms Abalone.StructuralChapter.fam_afj
#print axioms Abalone.StructuralChapter.fam_agh
#print axioms Abalone.StructuralChapter.fam_agi
#print axioms Abalone.StructuralChapter.fam_agj
#print axioms Abalone.StructuralChapter.fam_ahi
#print axioms Abalone.StructuralChapter.fam_ahj
#print axioms Abalone.StructuralChapter.fam_aij
#print axioms Abalone.StructuralChapter.fam_bcd
#print axioms Abalone.StructuralChapter.fam_bce
#print axioms Abalone.StructuralChapter.fam_bcf
#print axioms Abalone.StructuralChapter.fam_bcg
#print axioms Abalone.StructuralChapter.fam_bch
#print axioms Abalone.StructuralChapter.fam_bci
#print axioms Abalone.StructuralChapter.fam_bcj
#print axioms Abalone.StructuralChapter.fam_bde
#print axioms Abalone.StructuralChapter.fam_bdf
#print axioms Abalone.StructuralChapter.fam_bdg
#print axioms Abalone.StructuralChapter.fam_bdh
#print axioms Abalone.StructuralChapter.fam_bdi
#print axioms Abalone.StructuralChapter.fam_bdj
#print axioms Abalone.StructuralChapter.fam_bef
#print axioms Abalone.StructuralChapter.fam_beg
#print axioms Abalone.StructuralChapter.fam_beh
#print axioms Abalone.StructuralChapter.fam_bei
#print axioms Abalone.StructuralChapter.fam_bej
#print axioms Abalone.StructuralChapter.fam_bfg
#print axioms Abalone.StructuralChapter.fam_bfh
#print axioms Abalone.StructuralChapter.fam_bfi
#print axioms Abalone.StructuralChapter.fam_bfj
#print axioms Abalone.StructuralChapter.fam_bgh
#print axioms Abalone.StructuralChapter.fam_bgi
#print axioms Abalone.StructuralChapter.fam_bgj
#print axioms Abalone.StructuralChapter.fam_bhi
#print axioms Abalone.StructuralChapter.fam_bhj
#print axioms Abalone.StructuralChapter.fam_bij
#print axioms Abalone.StructuralChapter.fam_cde
#print axioms Abalone.StructuralChapter.fam_cdf
#print axioms Abalone.StructuralChapter.fam_cdg
#print axioms Abalone.StructuralChapter.fam_cdh
#print axioms Abalone.StructuralChapter.fam_cdi
#print axioms Abalone.StructuralChapter.fam_cdj
#print axioms Abalone.StructuralChapter.fam_cef
#print axioms Abalone.StructuralChapter.fam_ceg
#print axioms Abalone.StructuralChapter.fam_ceh
#print axioms Abalone.StructuralChapter.fam_cei
#print axioms Abalone.StructuralChapter.fam_cej
#print axioms Abalone.StructuralChapter.fam_cfg
#print axioms Abalone.StructuralChapter.fam_cfh
#print axioms Abalone.StructuralChapter.fam_cfi
#print axioms Abalone.StructuralChapter.fam_cfj
#print axioms Abalone.StructuralChapter.fam_cgh
#print axioms Abalone.StructuralChapter.fam_cgi
#print axioms Abalone.StructuralChapter.fam_cgj
#print axioms Abalone.StructuralChapter.fam_chi
#print axioms Abalone.StructuralChapter.fam_chj
#print axioms Abalone.StructuralChapter.fam_cij
#print axioms Abalone.StructuralChapter.fam_def
#print axioms Abalone.StructuralChapter.fam_deg
#print axioms Abalone.StructuralChapter.fam_deh
#print axioms Abalone.StructuralChapter.fam_dei
#print axioms Abalone.StructuralChapter.fam_dej
#print axioms Abalone.StructuralChapter.fam_dfg
#print axioms Abalone.StructuralChapter.fam_dfh
#print axioms Abalone.StructuralChapter.fam_dfi
#print axioms Abalone.StructuralChapter.fam_dfj
#print axioms Abalone.StructuralChapter.fam_dgh
#print axioms Abalone.StructuralChapter.fam_dgi
#print axioms Abalone.StructuralChapter.fam_dgj
#print axioms Abalone.StructuralChapter.fam_dhi
#print axioms Abalone.StructuralChapter.fam_dhj
#print axioms Abalone.StructuralChapter.fam_dij
#print axioms Abalone.StructuralChapter.fam_efg
#print axioms Abalone.StructuralChapter.fam_efh
#print axioms Abalone.StructuralChapter.fam_efi
#print axioms Abalone.StructuralChapter.fam_efj
#print axioms Abalone.StructuralChapter.fam_egh
#print axioms Abalone.StructuralChapter.fam_egi
#print axioms Abalone.StructuralChapter.fam_egj
#print axioms Abalone.StructuralChapter.fam_ehi
#print axioms Abalone.StructuralChapter.fam_ehj
#print axioms Abalone.StructuralChapter.fam_eij
#print axioms Abalone.StructuralChapter.fam_fgh
#print axioms Abalone.StructuralChapter.fam_fgi
#print axioms Abalone.StructuralChapter.fam_fgj
#print axioms Abalone.StructuralChapter.fam_fhi
#print axioms Abalone.StructuralChapter.fam_fhj
#print axioms Abalone.StructuralChapter.fam_fij
#print axioms Abalone.StructuralChapter.fam_ghi
#print axioms Abalone.StructuralChapter.fam_ghj
#print axioms Abalone.StructuralChapter.fam_gij
#print axioms Abalone.StructuralChapter.fam_hij
#print axioms Abalone.StructuralChapter.fam_all
#print axioms Abalone.StructuralChapter.rep_family
#print axioms Abalone.StructuralChapter.won_up
#print axioms Abalone.StructuralChapter.table_black
#print axioms Abalone.StructuralChapter.own_won
#print axioms Abalone.StructuralChapter.wait_won
#print axioms Abalone.StructuralChapter.kappa_safe
#print axioms Abalone.StructuralChapter.turn_of_move
#print axioms Abalone.StructuralChapter.rep_live
#print axioms Abalone.StructuralChapter.word_img
#print axioms Abalone.StructuralChapter.word_pos
#print axioms Abalone.StructuralChapter.word_swap
#print axioms Abalone.StructuralChapter.wp_pos
#print axioms Abalone.StructuralChapter.wp_swap
#print axioms Abalone.StructuralChapter.step_pos
#print axioms Abalone.StructuralChapter.step_swap
#print axioms Abalone.StructuralChapter.step_canonical
#print axioms Abalone.StructuralChapter.step_all
#print axioms Abalone.StructuralChapter.scan_ok
#print axioms Abalone.StructuralChapter.scan_at
#print axioms Abalone.StructuralChapter.scan_kappa
#print axioms Abalone.StructuralChapter.scan_c0
#print axioms Abalone.StructuralChapter.scan_safe
#print axioms Abalone.StructuralChapter.scan_win
#print axioms Abalone.StructuralChapter.scan_loss
#print axioms Abalone.StructuralChapter.scan_noTwo
#print axioms Abalone.StructuralChapter.scan_c0_kappa
#print axioms Abalone.StructuralChapter.scan_deep
#print axioms Abalone.StructuralChapter.fields_zero
#print axioms Abalone.StructuralChapter.wp_live
#print axioms Abalone.StructuralChapter.wp_ended
#print axioms Abalone.StructuralChapter.live_of_fB
#print axioms Abalone.StructuralChapter.live_of_fQ
#print axioms Abalone.StructuralChapter.live_of_safe
#print axioms Abalone.StructuralChapter.live_of_win
#print axioms Abalone.StructuralChapter.live_of_loss
#print axioms Abalone.StructuralChapter.safe_wp
#print axioms Abalone.StructuralChapter.step_parts
#print axioms Abalone.StructuralChapter.baseLe_iff
#print axioms Abalone.StructuralChapter.base_nonzero
#print axioms Abalone.StructuralChapter.concession_iff
#print axioms Abalone.StructuralChapter.qLe_iff
#print axioms Abalone.StructuralChapter.entryLe_iff
#print axioms Abalone.StructuralChapter.kappa_of_safe
#print axioms Abalone.StructuralChapter.base_won
#print axioms Abalone.StructuralChapter.q_won
#print axioms Abalone.StructuralChapter.entry_won
#print axioms Abalone.StructuralChapter.budget_won
#print axioms Abalone.StructuralChapter.codeW_iff
#print axioms Abalone.StructuralChapter.codeL_iff
#print axioms Abalone.StructuralChapter.win_budget
#print axioms Abalone.StructuralChapter.loss_budget
#print axioms Abalone.StructuralChapter.tagged_named
#print axioms Abalone.StructuralChapter.claims_ok
#print axioms Abalone.StructuralChapter.claim_at
#print axioms Abalone.StructuralChapter.win_flag
#print axioms Abalone.StructuralChapter.loss_flag
#print axioms Abalone.StructuralChapter.mem_of_tag
#print axioms Abalone.StructuralChapter.tag_of_mem
#print axioms Abalone.StructuralChapter.base_odd
#print axioms Abalone.StructuralChapter.q_le_ten
#print axioms Abalone.StructuralChapter.entry_le_eleven
#print axioms Abalone.StructuralChapter.q_ab
#print axioms Abalone.StructuralChapter.kinds_cover
#print axioms Abalone.StructuralChapter.slow_c1
#print axioms Abalone.StructuralChapter.q8
#print axioms Abalone.StructuralChapter.w9
#print axioms Abalone.StructuralChapter.w9_won
#print axioms Abalone.StructuralChapter.win_within
#print axioms Abalone.StructuralChapter.loss_within
#print axioms Abalone.StructuralChapter.a_win
#print axioms Abalone.StructuralChapter.a_loss
#print axioms Abalone.StructuralChapter.b_loss
#print axioms Abalone.StructuralChapter.ordinary_win
#print axioms Abalone.StructuralChapter.ordinary_route
#print axioms Abalone.StructuralChapter.b_loss_orbit
#print axioms Abalone.StructuralChapter.s_win
#print axioms Abalone.StructuralChapter.s_loss
#print axioms Abalone.StructuralChapter.n_win
#print axioms Abalone.StructuralChapter.n_loss
#print axioms Abalone.StructuralChapter.e_win
#print axioms Abalone.StructuralChapter.e_loss
#print axioms Abalone.StructuralChapter.dbg_W
#print axioms Abalone.StructuralChapter.dbg_L
#print axioms Abalone.StructuralChapter.member_flags
#print axioms Abalone.StructuralChapter.deep_loss_within
#print axioms Abalone.StructuralChapter.deep_win_within
#print axioms Abalone.StructuralChapter.x_star_within
#print axioms Abalone.StructuralChapter.long_loss_within
#print axioms Abalone.StructuralChapter.q_star_within
#print axioms Abalone.StructuralChapter.qp2_is_xstar
#print axioms Abalone.StructuralChapter.qp1_within
#print axioms Abalone.StructuralChapter.nx_are_long
#print axioms Abalone.StructuralChapter.deep_win_enters
#print axioms Abalone.StructuralChapter.live_of_named
#print axioms Abalone.StructuralChapter.named_live
#print axioms Abalone.StructuralChapter.enter_of
#print axioms Abalone.StructuralChapter.deep_split
#print axioms Abalone.StructuralChapter.n_deep_orbit
#print axioms Abalone.StructuralChapter.n_loss_avoids_deep
#print axioms Abalone.StructuralChapter.n_x_orbit
#print axioms Abalone.StructuralChapter.e_long_orbit
#print axioms Abalone.StructuralChapter.s_q_orbit
#print axioms Abalone.StructuralChapter.rows_member
#print axioms Abalone.StructuralChapter.qp_ok
#print axioms Abalone.StructuralChapter.np_ok
#print axioms Abalone.StructuralChapter.nx_ok
#print axioms Abalone.StructuralChapter.eb_ok
#print axioms Abalone.StructuralChapter.qstar_pre
#print axioms Abalone.StructuralChapter.n_deep_pre
#print axioms Abalone.StructuralChapter.n_xstar_pre
#print axioms Abalone.StructuralChapter.e_long_pre
#print axioms Abalone.StructuralChapter.entry_row
#print axioms Abalone.StructuralChapter.shallow_ok
#print axioms Abalone.StructuralChapter.bypass_ok
#print axioms Abalone.StructuralChapter.six_ok
#print axioms Abalone.StructuralChapter.six_total
#print axioms Abalone.StructuralChapter.six_concessions
#print axioms Abalone.StructuralArgument.set_ext
#print axioms Abalone.StructuralArgument.anatomy
#print axioms Abalone.StructuralArgument.own_eq_origin
#print axioms Abalone.StructuralArgument.move_or_pass
#print axioms Abalone.StructuralArgument.moving_eq_own
#print axioms Abalone.StructuralArgument.opposing_eq_other
#print axioms Abalone.StructuralArgument.quiet_successor
#print axioms Abalone.StructuralArgument.push_next_free
#print axioms Abalone.StructuralArgument.own_other_disjoint
#print axioms Abalone.StructuralArgument.counts
#print axioms Abalone.StructuralArgument.winner_none_of_counts
#print axioms Abalone.StructuralArgument.kappa_of_safe
#print axioms Abalone.StructuralArgument.slow_arrival
#print axioms Abalone.StructuralArgument.immediate_unguarded
#print axioms Abalone.StructuralArgument.entry_or_threat
#print axioms Abalone.StructuralArgument.entry_facts_ok
#print axioms Abalone.StructuralArgument.fast_rows_ok
#print axioms Abalone.StructuralArgument.kept_rows_ok
#print axioms Abalone.StructuralArgument.corner_rows_ok
#print axioms Abalone.StructuralArgument.own_transform
#print axioms Abalone.StructuralArgument.other_transform
#print axioms Abalone.StructuralArgument.slowShape_of
#print axioms Abalone.StructuralArgument.slow_c1
#print axioms Abalone.StructuralArgument.filter_length_le
#print axioms Abalone.StructuralArgument.filter_length_lt
#print axioms Abalone.StructuralArgument.push_lands
#print axioms Abalone.StructuralArgument.board_eq_before
#print axioms Abalone.StructuralArgument.pre_of_check
#print axioms Abalone.StructuralArgument.rows_are_moves
#print axioms Abalone.StructuralArgument.qp_check
#print axioms Abalone.StructuralArgument.nx_check
#print axioms Abalone.StructuralArgument.np_check
#print axioms Abalone.StructuralArgument.eb_check
#print axioms Abalone.StructuralArgument.own_one_of_kindS
#print axioms Abalone.StructuralArgument.own_none_of_kindE
#print axioms Abalone.StructuralArgument.own_none_of_kindN
#print axioms Abalone.StructuralArgument.target_live
#print axioms Abalone.StructuralArgument.qstar_pre
#print axioms Abalone.StructuralArgument.n_xstar_pre
#print axioms Abalone.StructuralArgument.n_deep_pre
#print axioms Abalone.StructuralArgument.e_long_pre
#print axioms Abalone.StructuralArgument.tableOf_le
#print axioms Abalone.StructuralArgument.kappa_of_c0
#print axioms Abalone.StructuralArgument.base_of_c0
#print axioms Abalone.StructuralArgument.base_nine
#print axioms Abalone.StructuralArgument.pushes_take_both
#print axioms Abalone.StructuralArgument.any_isSome
#print axioms Abalone.StructuralArgument.no_arrival_against_both
#print axioms Abalone.StructuralArgument.no_entry_against_both
#print axioms Abalone.StructuralArgument.no_safe_entry
#print axioms Abalone.StructuralArgument.plain_rows_ok
#print axioms Abalone.StructuralArgument.corner_rows_reverse
#print axioms Abalone.StructuralArgument.corner_not_q
#print axioms Abalone.StructuralArgument.corner_star
#print axioms Abalone.StructuralArgument.star_is_slow
#print axioms Abalone.StructuralArgument.slow_rows_cover
#print axioms Abalone.StructuralArgument.slowFirst_of_shape
#print axioms Abalone.StructuralArgument.slow_pair
#print axioms Abalone.StructuralArgument.disjoint_sets_of
#print axioms Abalone.StructuralArgument.triple_of
#print axioms Abalone.StructuralArgument.slow_concession_is_star
#print axioms Abalone.StructuralArgument.q8
#print axioms Abalone.StructuralArgument.q_ten
#print axioms Abalone.StructuralArgument.qLe_concession
#print axioms Abalone.StructuralArgument.s_reply_cases
#print axioms Abalone.StructuralArgument.kinds_of_one
#print axioms Abalone.StructuralArgument.kindA_of_other
#print axioms Abalone.StructuralArgument.q_a
#print axioms Abalone.StructuralArgument.pair_attackers_ten
#print axioms Abalone.StructuralArgument.q_b_rows
#print axioms Abalone.StructuralArgument.q_b
#print axioms Abalone.StructuralArgument.qp_orbit_check
#print axioms Abalone.StructuralArgument.qp1_fast
#print axioms Abalone.StructuralArgument.qp2_copies
#print axioms Abalone.StructuralArgument.star_live
#print axioms Abalone.StructuralArgument.xstar_slow
#print axioms Abalone.StructuralArgument.base_mono
#print axioms Abalone.StructuralArgument.w9
#print axioms Abalone.StructuralArgument.base_won
#print axioms Abalone.StructuralArgument.q_won
#print axioms Abalone.StructuralArgument.entry_won
#print axioms Abalone.StructuralArgument.q8_won
#print axioms Abalone.StructuralArgument.w9_won
#print axioms Abalone.StructuralArgument.q_le_ten
#print axioms Abalone.StructuralArgument.entry_le_eleven
#print axioms Abalone.StructuralArgument.pos_of_board
#print axioms Abalone.StructuralArgument.qp1_within
#print axioms Abalone.StructuralArgument.entry_row
#print axioms Abalone.StructuralArgument.shallow_ok
#print axioms Abalone.StructuralArgument.bypass_ok
#print axioms Abalone.StructuralArgument.six_ok
#print axioms Abalone.StructuralArgument.six_concessions
#print axioms Abalone.StructuralArgument.np_evidence
#print axioms Abalone.StructuralArgument.six_live
#print axioms Abalone.StructuralArgument.np_won
#print axioms Abalone.StructuralArgument.onLive_at
#print axioms Abalone.StructuralArgument.sq_ok
#print axioms Abalone.StructuralArgument.deep_rows_real
#print axioms Abalone.StructuralArgument.deep_rest
#print axioms Abalone.StructuralArgument.deep_copies
#print axioms Abalone.StructuralArgument.deep_loss_within
#print axioms Abalone.StructuralArgument.deep_win_moves
#print axioms Abalone.StructuralArgument.deep_live
#print axioms Abalone.StructuralArgument.deep_win_within
#print axioms Abalone.StructuralArgument.x_star_entries
#print axioms Abalone.StructuralArgument.x_star_within
#print axioms Abalone.StructuralArgument.long_copies
#print axioms Abalone.StructuralArgument.long_loss_within
#print axioms Abalone.StructuralClasses.shallow_copies
#print axioms Abalone.StructuralClasses.shallow_nine
#print axioms Abalone.StructuralClasses.bx7_copies
#print axioms Abalone.StructuralClasses.bx_tactic
#print axioms Abalone.StructuralClasses.np_copies
#print axioms Abalone.StructuralClasses.bypass_copies
#print axioms Abalone.StructuralClasses.nx_long
#print axioms Abalone.StructuralClasses.reverse_mem
#print axioms Abalone.StructuralClasses.deep_reverse
#print axioms Abalone.StructuralClasses.x_reverse
#print axioms Abalone.StructuralClasses.long_reverse
#print axioms Abalone.StructuralClasses.deep_alive
#print axioms Abalone.StructuralClasses.x_alive
#print axioms Abalone.StructuralClasses.long_alive
#print axioms Abalone.StructuralClasses.n_x_orbit
#print axioms Abalone.StructuralClasses.e_long_orbit
#print axioms Abalone.StructuralClasses.n_deep_win
#print axioms Abalone.StructuralClasses.deep_left
#print axioms Abalone.StructuralClasses.deep_right
#print axioms Abalone.StructuralClasses.c0_won
#print axioms Abalone.StructuralClasses.c1_won
#print axioms Abalone.StructuralClasses.reply_won
#print axioms Abalone.StructuralClasses.a_win
#print axioms Abalone.StructuralClasses.safe_of_lossA
#print axioms Abalone.StructuralClasses.a_loss
#print axioms Abalone.StructuralClasses.b_loss
#print axioms Abalone.StructuralClasses.bx_won
#print axioms Abalone.StructuralClasses.qEntry_entry
#print axioms Abalone.StructuralClasses.ordinary_win
#print axioms Abalone.StructuralClasses.ordinary_route
#print axioms Abalone.StructuralClasses.low_win
#print axioms Abalone.StructuralClasses.s_loss
#print axioms Abalone.StructuralClasses.low_loss
#print axioms Abalone.StructuralClasses.enter_loss
#print axioms Abalone.StructuralClasses.n_win
#print axioms Abalone.StructuralClasses.n_loss
#print axioms Abalone.StructuralClasses.n_loss_all
#print axioms Abalone.StructuralClasses.e_win
#print axioms Abalone.StructuralClasses.e_loss
#print axioms Abalone.StructuralClasses.dbg_win
#print axioms Abalone.StructuralClasses.dbg_loss
#print axioms Abalone.StructuralClasses.wle_step
#print axioms Abalone.StructuralClasses.lle_step
#print axioms Abalone.StructuralClasses.wle_up
#print axioms Abalone.StructuralClasses.lle_up
#print axioms Abalone.StructuralClasses.owns_turn
#print axioms Abalone.StructuralClasses.owns_other
#print axioms Abalone.StructuralClasses.enter_level
#print axioms Abalone.StructuralClasses.every_level
#print axioms Abalone.StructuralClasses.c0_level
#print axioms Abalone.StructuralClasses.safe_level
#print axioms Abalone.StructuralClasses.c1_level
#print axioms Abalone.StructuralClasses.conceded_level
#print axioms Abalone.StructuralClasses.conc_level
#print axioms Abalone.StructuralClasses.qEntry_level
#print axioms Abalone.StructuralClasses.entry_qEntry
#print axioms Abalone.StructuralClasses.reply_level
#print axioms Abalone.StructuralClasses.ordinary_level
#print axioms Abalone.StructuralClasses.deep_loss_level
#print axioms Abalone.StructuralClasses.bx_level
#print axioms Abalone.StructuralClasses.deep_win_level
#print axioms Abalone.StructuralClasses.low_win_level
#print axioms Abalone.StructuralClasses.low_loss_level
#print axioms Abalone.StructuralClasses.n_loss_level
#print axioms Abalone.StructuralClasses.n_win_level
#print axioms Abalone.StructuralClasses.e_win_level
#print axioms Abalone.StructuralClasses.sWin_W
#print axioms Abalone.StructuralClasses.sLoss_L
#print axioms Abalone.StructuralClasses.win_loss_disjoint
#print axioms Abalone.StructuralClasses.n_deep_orbit
#print axioms Abalone.StructuralClasses.n_loss_avoids_deep
#print axioms Abalone.StructuralClasses.kinds_cover
#print axioms Abalone.StructuralClasses.pushes_move_center
#print axioms Abalone.StructuralClasses.keeps_other
#print axioms Abalone.StructuralClasses.n_arrival
#print axioms Abalone.StructuralClasses.e_arrival
#print axioms Abalone.StructuralDNB.candidate_scan
#print axioms Abalone.StructuralDNB.b_candidates
#print axioms Abalone.StructuralDNB.escapes
#print axioms Abalone.StructuralDNB.wle_live
#print axioms Abalone.StructuralDNB.lle_live
#print axioms Abalone.StructuralDNB.wle_cases
#print axioms Abalone.StructuralDNB.lle_cases
#print axioms Abalone.StructuralDNB.guard_not_L
#print axioms Abalone.StructuralDNB.not_W
#print axioms Abalone.StructuralDNB.draw_not_W
#print axioms Abalone.StructuralDNB.draws_held
#print axioms Abalone.StructuralDNB.draw_not_L
#print axioms Abalone.StructuralDNB.b_of_W
#print axioms Abalone.StructuralDNB.b_of_L
#print axioms Abalone.StructuralDNB.dn_b
#print axioms Abalone.StructuralEDirect.row_abc
#print axioms Abalone.StructuralEDirect.row_hij
#print axioms Abalone.StructuralEDirect.row_abd
#print axioms Abalone.StructuralEDirect.row_bcg
#print axioms Abalone.StructuralEDirect.row_dhi
#print axioms Abalone.StructuralEDirect.row_gij
#print axioms Abalone.StructuralEDirect.row_abg
#print axioms Abalone.StructuralEDirect.row_bcd
#print axioms Abalone.StructuralEDirect.row_dij
#print axioms Abalone.StructuralEDirect.row_ghi
#print axioms Abalone.StructuralEDirect.row_abh
#print axioms Abalone.StructuralEDirect.row_ahi
#print axioms Abalone.StructuralEDirect.row_bcj
#print axioms Abalone.StructuralEDirect.row_cij
#print axioms Abalone.StructuralEDirect.row_abi
#print axioms Abalone.StructuralEDirect.row_bci
#print axioms Abalone.StructuralEDirect.row_bhi
#print axioms Abalone.StructuralEDirect.row_bij
#print axioms Abalone.StructuralEDirect.row_abj
#print axioms Abalone.StructuralEDirect.row_aij
#print axioms Abalone.StructuralEDirect.row_bch
#print axioms Abalone.StructuralEDirect.row_chi
#print axioms Abalone.StructuralEDirect.row_acd
#print axioms Abalone.StructuralEDirect.row_acg
#print axioms Abalone.StructuralEDirect.row_dhj
#print axioms Abalone.StructuralEDirect.row_ghj
#print axioms Abalone.StructuralEDirect.row_ach
#print axioms Abalone.StructuralEDirect.row_acj
#print axioms Abalone.StructuralEDirect.row_ahj
#print axioms Abalone.StructuralEDirect.row_chj
#print axioms Abalone.StructuralEDirect.row_aci
#print axioms Abalone.StructuralEDirect.row_bhj
#print axioms Abalone.StructuralEDirect.row_adg
#print axioms Abalone.StructuralEDirect.row_cdg
#print axioms Abalone.StructuralEDirect.row_dgh
#print axioms Abalone.StructuralEDirect.row_dgj
#print axioms Abalone.StructuralEDirect.row_adh
#print axioms Abalone.StructuralEDirect.row_cgj
#print axioms Abalone.StructuralEDirect.row_adi
#print axioms Abalone.StructuralEDirect.row_bdh
#print axioms Abalone.StructuralEDirect.row_bgj
#print axioms Abalone.StructuralEDirect.row_cgi
#print axioms Abalone.StructuralEDirect.row_adj
#print axioms Abalone.StructuralEDirect.row_agj
#print axioms Abalone.StructuralEDirect.row_cdh
#print axioms Abalone.StructuralEDirect.row_cgh
#print axioms Abalone.StructuralEDirect.row_agh
#print axioms Abalone.StructuralEDirect.row_cdj
#print axioms Abalone.StructuralEDirect.row_agi
#print axioms Abalone.StructuralEDirect.row_bdj
#print axioms Abalone.StructuralEDirect.row_bgh
#print axioms Abalone.StructuralEDirect.row_cdi
#print axioms Abalone.StructuralEDirect.row_bdg
#print axioms Abalone.StructuralEDirect.row_dgi
#print axioms Abalone.StructuralEDirect.row_bdi
#print axioms Abalone.StructuralEDirect.row_bgi
#print axioms Abalone.StructuralEDirect.outer_cover
#print axioms Abalone.StructuralEDirect.all_rows
#print axioms Abalone.StructuralEDirect.at_board
#print axioms Abalone.StructuralEDirect.no_two_of_none
#print axioms Abalone.StructuralEDirect.not_lle0
#print axioms Abalone.StructuralEDirect.e_not_L
#print axioms Abalone.StructuralEDirect.e_L_in_K
#print axioms Abalone.StructuralEDirect.e_internal
#print axioms Abalone.StructuralEDirect.e_exit
#print axioms Abalone.StructuralDNS.split_cover
#print axioms Abalone.StructuralDNS.row_abe
#print axioms Abalone.StructuralDNS.row_abf
#print axioms Abalone.StructuralDNS.row_ace
#print axioms Abalone.StructuralDNS.row_acf
#print axioms Abalone.StructuralDNS.row_ade
#print axioms Abalone.StructuralDNS.row_adf
#print axioms Abalone.StructuralDNS.row_aeg
#print axioms Abalone.StructuralDNS.row_aeh
#print axioms Abalone.StructuralDNS.row_aei
#print axioms Abalone.StructuralDNS.row_aej
#print axioms Abalone.StructuralDNS.row_afg
#print axioms Abalone.StructuralDNS.row_afh
#print axioms Abalone.StructuralDNS.row_afi
#print axioms Abalone.StructuralDNS.row_afj
#print axioms Abalone.StructuralDNS.row_bce
#print axioms Abalone.StructuralDNS.row_bcf
#print axioms Abalone.StructuralDNS.row_bde
#print axioms Abalone.StructuralDNS.row_bdf
#print axioms Abalone.StructuralDNS.row_beg
#print axioms Abalone.StructuralDNS.row_beh
#print axioms Abalone.StructuralDNS.row_bei
#print axioms Abalone.StructuralDNS.row_bej
#print axioms Abalone.StructuralDNS.row_bfg
#print axioms Abalone.StructuralDNS.row_bfh
#print axioms Abalone.StructuralDNS.row_bfi
#print axioms Abalone.StructuralDNS.row_bfj
#print axioms Abalone.StructuralDNS.row_cde
#print axioms Abalone.StructuralDNS.row_cdf
#print axioms Abalone.StructuralDNS.row_ceg
#print axioms Abalone.StructuralDNS.row_ceh
#print axioms Abalone.StructuralDNS.row_cei
#print axioms Abalone.StructuralDNS.row_cej
#print axioms Abalone.StructuralDNS.row_cfg
#print axioms Abalone.StructuralDNS.row_cfh
#print axioms Abalone.StructuralDNS.row_cfi
#print axioms Abalone.StructuralDNS.row_cfj
#print axioms Abalone.StructuralDNS.row_deg
#print axioms Abalone.StructuralDNS.row_deh
#print axioms Abalone.StructuralDNS.row_dei
#print axioms Abalone.StructuralDNS.row_dej
#print axioms Abalone.StructuralDNS.row_dfg
#print axioms Abalone.StructuralDNS.row_dfh
#print axioms Abalone.StructuralDNS.row_dfi
#print axioms Abalone.StructuralDNS.row_dfj
#print axioms Abalone.StructuralDNS.row_egh
#print axioms Abalone.StructuralDNS.row_egi
#print axioms Abalone.StructuralDNS.row_egj
#print axioms Abalone.StructuralDNS.row_ehi
#print axioms Abalone.StructuralDNS.row_ehj
#print axioms Abalone.StructuralDNS.row_eij
#print axioms Abalone.StructuralDNS.row_fgh
#print axioms Abalone.StructuralDNS.row_fgi
#print axioms Abalone.StructuralDNS.row_fgj
#print axioms Abalone.StructuralDNS.row_fhi
#print axioms Abalone.StructuralDNS.row_fhj
#print axioms Abalone.StructuralDNS.row_fij
#print axioms Abalone.StructuralDNS.all_rows
#print axioms Abalone.StructuralDNS.at_board
#print axioms Abalone.StructuralDNS.keep_not_L
#print axioms Abalone.StructuralDNS.not_W_kept
#print axioms Abalone.StructuralDNS.s_of_W
#print axioms Abalone.StructuralDNS.dn_s
#print axioms Abalone.StructuralSCurrent.row_abe
#print axioms Abalone.StructuralSCurrent.row_abf
#print axioms Abalone.StructuralSCurrent.row_ace
#print axioms Abalone.StructuralSCurrent.row_acf
#print axioms Abalone.StructuralSCurrent.row_ade
#print axioms Abalone.StructuralSCurrent.row_adf
#print axioms Abalone.StructuralSCurrent.row_aeg
#print axioms Abalone.StructuralSCurrent.row_aeh
#print axioms Abalone.StructuralSCurrent.row_aei
#print axioms Abalone.StructuralSCurrent.row_aej
#print axioms Abalone.StructuralSCurrent.row_afg
#print axioms Abalone.StructuralSCurrent.row_afh
#print axioms Abalone.StructuralSCurrent.row_afi
#print axioms Abalone.StructuralSCurrent.row_afj
#print axioms Abalone.StructuralSCurrent.row_bce
#print axioms Abalone.StructuralSCurrent.row_bcf
#print axioms Abalone.StructuralSCurrent.row_bde
#print axioms Abalone.StructuralSCurrent.row_bdf
#print axioms Abalone.StructuralSCurrent.row_beg
#print axioms Abalone.StructuralSCurrent.row_beh
#print axioms Abalone.StructuralSCurrent.row_bei
#print axioms Abalone.StructuralSCurrent.row_bej
#print axioms Abalone.StructuralSCurrent.row_bfg
#print axioms Abalone.StructuralSCurrent.row_bfh
#print axioms Abalone.StructuralSCurrent.row_bfi
#print axioms Abalone.StructuralSCurrent.row_bfj
#print axioms Abalone.StructuralSCurrent.row_cde
#print axioms Abalone.StructuralSCurrent.row_cdf
#print axioms Abalone.StructuralSCurrent.row_ceg
#print axioms Abalone.StructuralSCurrent.row_ceh
#print axioms Abalone.StructuralSCurrent.row_cei
#print axioms Abalone.StructuralSCurrent.row_cej
#print axioms Abalone.StructuralSCurrent.row_cfg
#print axioms Abalone.StructuralSCurrent.row_cfh
#print axioms Abalone.StructuralSCurrent.row_cfi
#print axioms Abalone.StructuralSCurrent.row_cfj
#print axioms Abalone.StructuralSCurrent.row_deg
#print axioms Abalone.StructuralSCurrent.row_deh
#print axioms Abalone.StructuralSCurrent.row_dei
#print axioms Abalone.StructuralSCurrent.row_dej
#print axioms Abalone.StructuralSCurrent.row_dfg
#print axioms Abalone.StructuralSCurrent.row_dfh
#print axioms Abalone.StructuralSCurrent.row_dfi
#print axioms Abalone.StructuralSCurrent.row_dfj
#print axioms Abalone.StructuralSCurrent.row_egh
#print axioms Abalone.StructuralSCurrent.row_egi
#print axioms Abalone.StructuralSCurrent.row_egj
#print axioms Abalone.StructuralSCurrent.row_ehi
#print axioms Abalone.StructuralSCurrent.row_ehj
#print axioms Abalone.StructuralSCurrent.row_eij
#print axioms Abalone.StructuralSCurrent.row_fgh
#print axioms Abalone.StructuralSCurrent.row_fgi
#print axioms Abalone.StructuralSCurrent.row_fgj
#print axioms Abalone.StructuralSCurrent.row_fhi
#print axioms Abalone.StructuralSCurrent.row_fhj
#print axioms Abalone.StructuralSCurrent.row_fij
#print axioms Abalone.StructuralSCurrent.all_rows
#print axioms Abalone.StructuralSCurrent.at_board
#print axioms Abalone.StructuralSCurrent.s_not_L
#print axioms Abalone.StructuralSCurrent.s_of_L
#print axioms Abalone.StructuralClassBridge.no_two_of_one
#print axioms Abalone.StructuralClassBridge.immediate_of_level0
#print axioms Abalone.StructuralClassBridge.low_of_W
#print axioms Abalone.StructuralClassBridge.low_of_L
#print axioms Abalone.StructuralClassBridge.n_of_W
#print axioms Abalone.StructuralClassBridge.n_of_L
#print axioms Abalone.StructuralClassBridge.e_of_W
#print axioms Abalone.StructuralClassBridge.W_sWin
#print axioms Abalone.StructuralClassBridge.e_of_L
#print axioms Abalone.StructuralClassBridge.L_sLoss
#print axioms Abalone.StructuralClassBridge.sWin_iff
#print axioms Abalone.StructuralClassBridge.sLoss_iff
#print axioms Abalone.StructuralClassBridge.a_win
#print axioms Abalone.StructuralClassBridge.a_loss
#print axioms Abalone.StructuralClassBridge.b_loss
#print axioms Abalone.StructuralClassBridge.s_win
#print axioms Abalone.StructuralClassBridge.s_loss
#print axioms Abalone.StructuralClassBridge.ordinary_win
#print axioms Abalone.StructuralClassBridge.ordinary_route
#print axioms Abalone.StructuralClassBridge.n_win
#print axioms Abalone.StructuralClassBridge.n_loss
#print axioms Abalone.StructuralClassBridge.e_win
#print axioms Abalone.StructuralClassBridge.e_loss
#print axioms Abalone.StructuralClassBridge.dbg_W
#print axioms Abalone.StructuralClassBridge.dbg_L
#print axioms Abalone.StructuralProse.blocks_eq
#print axioms Abalone.StructuralProse.everyBoard_of_parts
#print axioms Abalone.StructuralProse.rule_abc
#print axioms Abalone.StructuralProse.rule_hij
#print axioms Abalone.StructuralProse.rule_abd
#print axioms Abalone.StructuralProse.rule_bcg
#print axioms Abalone.StructuralProse.rule_dhi
#print axioms Abalone.StructuralProse.rule_gij
#print axioms Abalone.StructuralProse.rule_abg
#print axioms Abalone.StructuralProse.rule_bcd
#print axioms Abalone.StructuralProse.rule_dij
#print axioms Abalone.StructuralProse.rule_ghi
#print axioms Abalone.StructuralProse.rule_abh
#print axioms Abalone.StructuralProse.rule_ahi
#print axioms Abalone.StructuralProse.rule_bcj
#print axioms Abalone.StructuralProse.rule_cij
#print axioms Abalone.StructuralProse.rule_abi
#print axioms Abalone.StructuralProse.rule_bci
#print axioms Abalone.StructuralProse.rule_bhi
#print axioms Abalone.StructuralProse.rule_bij
#print axioms Abalone.StructuralProse.rule_abj
#print axioms Abalone.StructuralProse.rule_aij
#print axioms Abalone.StructuralProse.rule_bch
#print axioms Abalone.StructuralProse.rule_chi
#print axioms Abalone.StructuralProse.rule_acd
#print axioms Abalone.StructuralProse.rule_acg
#print axioms Abalone.StructuralProse.rule_dhj
#print axioms Abalone.StructuralProse.rule_ghj
#print axioms Abalone.StructuralProse.rule_ach
#print axioms Abalone.StructuralProse.rule_acj
#print axioms Abalone.StructuralProse.rule_ahj
#print axioms Abalone.StructuralProse.rule_chj
#print axioms Abalone.StructuralProse.rule_aci
#print axioms Abalone.StructuralProse.rule_bhj
#print axioms Abalone.StructuralProse.rule_adg
#print axioms Abalone.StructuralProse.rule_cdg
#print axioms Abalone.StructuralProse.rule_dgh
#print axioms Abalone.StructuralProse.rule_dgj
#print axioms Abalone.StructuralProse.rule_adh
#print axioms Abalone.StructuralProse.rule_cgj
#print axioms Abalone.StructuralProse.rule_adi
#print axioms Abalone.StructuralProse.rule_bdh
#print axioms Abalone.StructuralProse.rule_bgj
#print axioms Abalone.StructuralProse.rule_cgi
#print axioms Abalone.StructuralProse.rule_adj
#print axioms Abalone.StructuralProse.rule_agj
#print axioms Abalone.StructuralProse.rule_cdh
#print axioms Abalone.StructuralProse.rule_cgh
#print axioms Abalone.StructuralProse.rule_agh
#print axioms Abalone.StructuralProse.rule_cdj
#print axioms Abalone.StructuralProse.rule_agi
#print axioms Abalone.StructuralProse.rule_bdj
#print axioms Abalone.StructuralProse.rule_bgh
#print axioms Abalone.StructuralProse.rule_cdi
#print axioms Abalone.StructuralProse.rule_bdg
#print axioms Abalone.StructuralProse.rule_dgi
#print axioms Abalone.StructuralProse.rule_bdi
#print axioms Abalone.StructuralProse.rule_bgi
#print axioms Abalone.StructuralProse.rule_rows
#print axioms Abalone.StructuralProse.targets_center
#print axioms Abalone.StructuralProse.rule_held_of
#print axioms Abalone.StructuralProse.rule_at_board
#print axioms Abalone.StructuralProse.e_not_L_rule
#print axioms Abalone.StructuralProse.seventeen
#print axioms Abalone.StructuralProse.ef_general_0
#print axioms Abalone.StructuralProse.ef_general_1
#print axioms Abalone.StructuralProse.ef_general_2
#print axioms Abalone.StructuralProse.ef_general_3
#print axioms Abalone.StructuralProse.ef_general_4
#print axioms Abalone.StructuralProse.ef_general_5
#print axioms Abalone.StructuralProse.ef_general_6
#print axioms Abalone.StructuralProse.ef_general_7
#print axioms Abalone.StructuralProse.ef_general_8
#print axioms Abalone.StructuralProse.ef_general_9
#print axioms Abalone.StructuralProse.ef_general
#print axioms Abalone.StructuralProse.rows_ok
#print axioms Abalone.StructuralProse.pairs_legal
#print axioms Abalone.StructuralProse.complete_all_0
#print axioms Abalone.StructuralProse.complete_all_1
#print axioms Abalone.StructuralProse.complete_all_2
#print axioms Abalone.StructuralProse.complete_all_3
#print axioms Abalone.StructuralProse.complete_all_4
#print axioms Abalone.StructuralProse.complete_all_5
#print axioms Abalone.StructuralProse.complete_all_6
#print axioms Abalone.StructuralProse.complete_all_7
#print axioms Abalone.StructuralProse.complete_all_8
#print axioms Abalone.StructuralProse.complete_all_9
#print axioms Abalone.StructuralProse.complete_all
#print axioms Abalone.StructuralProse.quiet_all_0
#print axioms Abalone.StructuralProse.quiet_all_1
#print axioms Abalone.StructuralProse.quiet_all_2
#print axioms Abalone.StructuralProse.quiet_all_3
#print axioms Abalone.StructuralProse.quiet_all_4
#print axioms Abalone.StructuralProse.quiet_all_5
#print axioms Abalone.StructuralProse.quiet_all_6
#print axioms Abalone.StructuralProse.quiet_all_7
#print axioms Abalone.StructuralProse.quiet_all_8
#print axioms Abalone.StructuralProse.quiet_all_9
#print axioms Abalone.StructuralProse.quiet_all
#print axioms Abalone.StructuralProse.doubles_ok
#print axioms Abalone.StructuralProse.double_all_0
#print axioms Abalone.StructuralProse.double_all_1
#print axioms Abalone.StructuralProse.double_all_2
#print axioms Abalone.StructuralProse.double_all_3
#print axioms Abalone.StructuralProse.double_all_4
#print axioms Abalone.StructuralProse.double_all_5
#print axioms Abalone.StructuralProse.double_all_6
#print axioms Abalone.StructuralProse.double_all_7
#print axioms Abalone.StructuralProse.double_all_8
#print axioms Abalone.StructuralProse.double_all_9
#print axioms Abalone.StructuralProse.double_all
#print axioms Abalone.StructuralProse.push_all_0
#print axioms Abalone.StructuralProse.push_all_1
#print axioms Abalone.StructuralProse.push_all_2
#print axioms Abalone.StructuralProse.push_all_3
#print axioms Abalone.StructuralProse.push_all_4
#print axioms Abalone.StructuralProse.push_all_5
#print axioms Abalone.StructuralProse.push_all_6
#print axioms Abalone.StructuralProse.push_all_7
#print axioms Abalone.StructuralProse.push_all_8
#print axioms Abalone.StructuralProse.push_all_9
#print axioms Abalone.StructuralProse.push_all
#print axioms Abalone.StructuralProse.inventory_ok
#print axioms Abalone.UpperSearch.ex_cons
#print axioms Abalone.UpperSearch.testBit_bit
#print axioms Abalone.UpperSearch.sh_bit
#print axioms Abalone.UpperSearch.fsucc_eq
#print axioms Abalone.UpperSearch.fstep_spec
#print axioms Abalone.UpperSearch.fold_spec
#print axioms Abalone.UpperSearch.fsucc_bit
#print axioms Abalone.UpperSearch.fsucc_ej
#print axioms Abalone.UpperSearch.wfold
#print axioms Abalone.UpperSearch.winNext_bit
#print axioms Abalone.UpperSearch.loseNext_bit
#print axioms Abalone.UpperSearch.spec_eq
#print axioms Abalone.UpperSearch.spec_fold
#print axioms Abalone.UpperSearch.spec_bit
#print axioms Abalone.UpperSearch.spec_ej
#print axioms Abalone.UpperSearch.win_iff
#print axioms Abalone.UpperSearch.lose_iff
#print axioms Abalone.UpperSearch.next_bits
#print axioms Abalone.UpperSearch.turn_other
#print axioms Abalone.UpperSearch.masks_succ_W
#print axioms Abalone.UpperSearch.masks_succ_L
#print axioms Abalone.UpperSearch.sound
#print axioms Abalone.UpperSearch.complete
#print axioms Abalone.UpperSearch.S_iff
#print axioms Abalone.UpperSearch.T_iff
#print axioms Abalone.UpperSearch.boundary
#print axioms Abalone.UpperSearch.keep
#print axioms Abalone.UpperSearch.s_nonloss
#print axioms Abalone.UpperSearch.within_twelve
#print axioms Abalone.UpperSearch.triples_eq
#print axioms Abalone.UpperSearch.agree_abc
#print axioms Abalone.UpperSearch.agree_abd
#print axioms Abalone.UpperSearch.agree_abe
#print axioms Abalone.UpperSearch.agree_abf
#print axioms Abalone.UpperSearch.agree_abg
#print axioms Abalone.UpperSearch.agree_abh
#print axioms Abalone.UpperSearch.agree_abi
#print axioms Abalone.UpperSearch.agree_abj
#print axioms Abalone.UpperSearch.agree_acd
#print axioms Abalone.UpperSearch.agree_ace
#print axioms Abalone.UpperSearch.agree_acf
#print axioms Abalone.UpperSearch.agree_acg
#print axioms Abalone.UpperSearch.agree_ach
#print axioms Abalone.UpperSearch.agree_aci
#print axioms Abalone.UpperSearch.agree_acj
#print axioms Abalone.UpperSearch.agree_ade
#print axioms Abalone.UpperSearch.agree_adf
#print axioms Abalone.UpperSearch.agree_adg
#print axioms Abalone.UpperSearch.agree_adh
#print axioms Abalone.UpperSearch.agree_adi
#print axioms Abalone.UpperSearch.agree_adj
#print axioms Abalone.UpperSearch.agree_aef
#print axioms Abalone.UpperSearch.agree_aeg
#print axioms Abalone.UpperSearch.agree_aeh
#print axioms Abalone.UpperSearch.agree_aei
#print axioms Abalone.UpperSearch.agree_aej
#print axioms Abalone.UpperSearch.agree_afg
#print axioms Abalone.UpperSearch.agree_afh
#print axioms Abalone.UpperSearch.agree_afi
#print axioms Abalone.UpperSearch.agree_afj
#print axioms Abalone.UpperSearch.agree_agh
#print axioms Abalone.UpperSearch.agree_agi
#print axioms Abalone.UpperSearch.agree_agj
#print axioms Abalone.UpperSearch.agree_ahi
#print axioms Abalone.UpperSearch.agree_ahj
#print axioms Abalone.UpperSearch.agree_aij
#print axioms Abalone.UpperSearch.agree_bcd
#print axioms Abalone.UpperSearch.agree_bce
#print axioms Abalone.UpperSearch.agree_bcf
#print axioms Abalone.UpperSearch.agree_bcg
#print axioms Abalone.UpperSearch.agree_bch
#print axioms Abalone.UpperSearch.agree_bci
#print axioms Abalone.UpperSearch.agree_bcj
#print axioms Abalone.UpperSearch.agree_bde
#print axioms Abalone.UpperSearch.agree_bdf
#print axioms Abalone.UpperSearch.agree_bdg
#print axioms Abalone.UpperSearch.agree_bdh
#print axioms Abalone.UpperSearch.agree_bdi
#print axioms Abalone.UpperSearch.agree_bdj
#print axioms Abalone.UpperSearch.agree_bef
#print axioms Abalone.UpperSearch.agree_beg
#print axioms Abalone.UpperSearch.agree_beh
#print axioms Abalone.UpperSearch.agree_bei
#print axioms Abalone.UpperSearch.agree_bej
#print axioms Abalone.UpperSearch.agree_bfg
#print axioms Abalone.UpperSearch.agree_bfh
#print axioms Abalone.UpperSearch.agree_bfi
#print axioms Abalone.UpperSearch.agree_bfj
#print axioms Abalone.UpperSearch.agree_bgh
#print axioms Abalone.UpperSearch.agree_bgi
#print axioms Abalone.UpperSearch.agree_bgj
#print axioms Abalone.UpperSearch.agree_bhi
#print axioms Abalone.UpperSearch.agree_bhj
#print axioms Abalone.UpperSearch.agree_bij
#print axioms Abalone.UpperSearch.agree_cde
#print axioms Abalone.UpperSearch.agree_cdf
#print axioms Abalone.UpperSearch.agree_cdg
#print axioms Abalone.UpperSearch.agree_cdh
#print axioms Abalone.UpperSearch.agree_cdi
#print axioms Abalone.UpperSearch.agree_cdj
#print axioms Abalone.UpperSearch.agree_cef
#print axioms Abalone.UpperSearch.agree_ceg
#print axioms Abalone.UpperSearch.agree_ceh
#print axioms Abalone.UpperSearch.agree_cei
#print axioms Abalone.UpperSearch.agree_cej
#print axioms Abalone.UpperSearch.agree_cfg
#print axioms Abalone.UpperSearch.agree_cfh
#print axioms Abalone.UpperSearch.agree_cfi
#print axioms Abalone.UpperSearch.agree_cfj
#print axioms Abalone.UpperSearch.agree_cgh
#print axioms Abalone.UpperSearch.agree_cgi
#print axioms Abalone.UpperSearch.agree_cgj
#print axioms Abalone.UpperSearch.agree_chi
#print axioms Abalone.UpperSearch.agree_chj
#print axioms Abalone.UpperSearch.agree_cij
#print axioms Abalone.UpperSearch.agree_def
#print axioms Abalone.UpperSearch.agree_deg
#print axioms Abalone.UpperSearch.agree_deh
#print axioms Abalone.UpperSearch.agree_dei
#print axioms Abalone.UpperSearch.agree_dej
#print axioms Abalone.UpperSearch.agree_dfg
#print axioms Abalone.UpperSearch.agree_dfh
#print axioms Abalone.UpperSearch.agree_dfi
#print axioms Abalone.UpperSearch.agree_dfj
#print axioms Abalone.UpperSearch.agree_dgh
#print axioms Abalone.UpperSearch.agree_dgi
#print axioms Abalone.UpperSearch.agree_dgj
#print axioms Abalone.UpperSearch.agree_dhi
#print axioms Abalone.UpperSearch.agree_dhj
#print axioms Abalone.UpperSearch.agree_dij
#print axioms Abalone.UpperSearch.agree_efg
#print axioms Abalone.UpperSearch.agree_efh
#print axioms Abalone.UpperSearch.agree_efi
#print axioms Abalone.UpperSearch.agree_efj
#print axioms Abalone.UpperSearch.agree_egh
#print axioms Abalone.UpperSearch.agree_egi
#print axioms Abalone.UpperSearch.agree_egj
#print axioms Abalone.UpperSearch.agree_ehi
#print axioms Abalone.UpperSearch.agree_ehj
#print axioms Abalone.UpperSearch.agree_eij
#print axioms Abalone.UpperSearch.agree_fgh
#print axioms Abalone.UpperSearch.agree_fgi
#print axioms Abalone.UpperSearch.agree_fgj
#print axioms Abalone.UpperSearch.agree_fhi
#print axioms Abalone.UpperSearch.agree_fhj
#print axioms Abalone.UpperSearch.agree_fij
#print axioms Abalone.UpperSearch.agree_ghi
#print axioms Abalone.UpperSearch.agree_ghj
#print axioms Abalone.UpperSearch.agree_gij
#print axioms Abalone.UpperSearch.agree_hij
#print axioms Abalone.UpperSearch.agree_rows
#print axioms Abalone.UpperSearch.agree
#print axioms Abalone.UpperSearch.fixed
#print axioms Abalone.UpperSearch.twelve
#print axioms Abalone.UpperSearch.loss_of_mask
#print axioms Abalone.UpperSearch.mask_of_loss
#print axioms Abalone.SearchSolution.wins_eleven
#print axioms Abalone.SearchSolution.win_eleven
#print axioms Abalone.SearchSolution.classify
#print axioms Abalone.SearchSolution.classify_exclusive
#print axioms Abalone.SearchSolution.finite_of_won
#print axioms Abalone.SearchSolution.not_both
#print axioms Abalone.SearchSolution.not_draw
#print axioms Abalone.SearchSolution.W_iff
#print axioms Abalone.SearchSolution.L_iff
#print axioms Abalone.SearchSolution.roots_not_eleven
#print axioms Abalone.SearchSolution.no_eleven
#print axioms Abalone.SearchSolution.maximum_twelve_search
#print axioms Abalone.SearchSolution.spread_code
#print axioms Abalone.SearchSolution.b2n_le
#print axioms Abalone.SearchSolution.tn_le
#print axioms Abalone.SearchSolution.idx_eq
#print axioms Abalone.SearchSolution.disj_at
#print axioms Abalone.SearchSolution.dg_le
#print axioms Abalone.SearchSolution.dg_inj
#print axioms Abalone.SearchSolution.cellSet_ext
#print axioms Abalone.SearchSolution.tn_inj
#print axioms Abalone.SearchSolution.idx_inj
#print axioms Abalone.SearchSolution.valid_disjoint
#print axioms Abalone.SearchSolution.live_disjoint
#print axioms Abalone.SearchSolution.twelve_mask
#print axioms Abalone.SearchSolution.roots24
#print axioms Abalone.SearchSolution.fold_bit
#print axioms Abalone.SearchSolution.mask_bit
#print axioms Abalone.SearchSolution.all_bit
#print axioms Abalone.SearchSolution.exactly_twelve
#print axioms Abalone.SearchSolution.exactly_twelve_any
#print axioms Abalone.StructuralProseRest.onLive_eq
#print axioms Abalone.StructuralProseRest.everyBoard_at
#print axioms Abalone.StructuralProseRest.ss_ok
#print axioms Abalone.StructuralProseRest.ss_cells
#print axioms Abalone.StructuralProseRest.ss_imgs
#print axioms Abalone.StructuralProseRest.ss_masks
#print axioms Abalone.StructuralProseRest.live_imgs
#print axioms Abalone.StructuralProseRest.bit_of_mem
#print axioms Abalone.StructuralProseRest.ss_status
#print axioms Abalone.StructuralProseRest.threat_0
#print axioms Abalone.StructuralProseRest.threat_1
#print axioms Abalone.StructuralProseRest.threat_2
#print axioms Abalone.StructuralProseRest.threat_3
#print axioms Abalone.StructuralProseRest.threat_4
#print axioms Abalone.StructuralProseRest.threat_5
#print axioms Abalone.StructuralProseRest.threat_6
#print axioms Abalone.StructuralProseRest.threat_7
#print axioms Abalone.StructuralProseRest.threat_8
#print axioms Abalone.StructuralProseRest.threat_9
#print axioms Abalone.StructuralProseRest.threat_all
#print axioms Abalone.StructuralProseRest.threat_cases
#print axioms Abalone.StructuralProseRest.reverse_rows
#print axioms Abalone.StructuralProseRest.pred_scan
#print axioms Abalone.StructuralProseRest.deep_facts
#print axioms Abalone.StructuralProseRest.reverse_complete
#print axioms Abalone.LowerPrincipal.nonloss_no_win
#print axioms Abalone.LowerPrincipal.line_sound
#print axioms Abalone.LowerPrincipal.efg_line
#print axioms Abalone.LowerPrincipal.h05_line
#print axioms Abalone.LowerPrincipal.h04_line
#print axioms Abalone.LowerPrincipal.efg_no_six
#print axioms Abalone.LowerPrincipal.h05_no_ten
#print axioms Abalone.LowerPrincipal.h04_no_ten
#print axioms Abalone.LowerPrincipal.h01_no_eleven
#print axioms Abalone.LowerPrincipal.h02_no_eleven
#print axioms Abalone.LowerPrincipal.h03_no_eleven
#print axioms Abalone.StructuralSDefense.nonloss_of_move
#print axioms Abalone.StructuralSDefense.s_0
#print axioms Abalone.StructuralSDefense.s_1
#print axioms Abalone.StructuralSDefense.s_2
#print axioms Abalone.StructuralSDefense.s_3
#print axioms Abalone.StructuralSDefense.s_4
#print axioms Abalone.StructuralSDefense.s_5
#print axioms Abalone.StructuralSDefense.s_6
#print axioms Abalone.StructuralSDefense.s_7
#print axioms Abalone.StructuralSDefense.s_8
#print axioms Abalone.StructuralSDefense.s_9
#print axioms Abalone.StructuralSDefense.cases_all
#print axioms Abalone.StructuralSDefense.check_at
#print axioms Abalone.StructuralSDefense.prose_cases
#print axioms Abalone.StructuralSDefense.two_five_R
#print axioms Abalone.StructuralSDefense.three_four_R
#print axioms Abalone.StructuralSDefense.x_on_s
#print axioms Abalone.StructuralSDefense.refuge_rows
#print axioms Abalone.StructuralSDefense.refuge_images
#print axioms Abalone.StructuralSDefense.won_nonloss
#print axioms Abalone.StructuralSDefense.black_nonloss
#print axioms Abalone.StructuralSDefense.current_nonloss
#print axioms Abalone.StructuralSDefense.zero_bits
#print axioms Abalone.StructuralSDefense.w_win
#print axioms Abalone.StructuralSDefense.lost_bit
#print axioms Abalone.StructuralSDefense.keep_prose
#print axioms Abalone.StructuralSDefense.draw_prose
#print axioms Abalone.StructuralRound.onLive_eq
#print axioms Abalone.StructuralRound.everyBoard_at
#print axioms Abalone.StructuralRound.nonloss_of_move
#print axioms Abalone.StructuralRound.replies_nonloss
#print axioms Abalone.StructuralRound.normalize_live
#print axioms Abalone.StructuralRound.src_source
#print axioms Abalone.StructuralRound.safe0_nonloss
#print axioms Abalone.StructuralRound.round1_nonloss
#print axioms Abalone.StructuralRound.ok_nonloss
#print axioms Abalone.StructuralRound.held_nonloss
#print axioms Abalone.StructuralRound.z_abc
#print axioms Abalone.StructuralRound.z_abd
#print axioms Abalone.StructuralRound.z_abe
#print axioms Abalone.StructuralRound.z_abf
#print axioms Abalone.StructuralRound.z_abg
#print axioms Abalone.StructuralRound.z_abh
#print axioms Abalone.StructuralRound.z_abi
#print axioms Abalone.StructuralRound.z_abj
#print axioms Abalone.StructuralRound.z_acd
#print axioms Abalone.StructuralRound.z_ace
#print axioms Abalone.StructuralRound.z_acf
#print axioms Abalone.StructuralRound.z_acg
#print axioms Abalone.StructuralRound.z_ach
#print axioms Abalone.StructuralRound.z_aci
#print axioms Abalone.StructuralRound.z_acj
#print axioms Abalone.StructuralRound.z_ade
#print axioms Abalone.StructuralRound.z_adf
#print axioms Abalone.StructuralRound.z_adg
#print axioms Abalone.StructuralRound.z_adh
#print axioms Abalone.StructuralRound.z_adi
#print axioms Abalone.StructuralRound.z_adj
#print axioms Abalone.StructuralRound.z_aef
#print axioms Abalone.StructuralRound.z_aeg
#print axioms Abalone.StructuralRound.z_aeh
#print axioms Abalone.StructuralRound.z_aei
#print axioms Abalone.StructuralRound.z_aej
#print axioms Abalone.StructuralRound.z_afg
#print axioms Abalone.StructuralRound.z_afh
#print axioms Abalone.StructuralRound.z_afi
#print axioms Abalone.StructuralRound.z_afj
#print axioms Abalone.StructuralRound.z_agh
#print axioms Abalone.StructuralRound.z_agi
#print axioms Abalone.StructuralRound.z_agj
#print axioms Abalone.StructuralRound.z_ahi
#print axioms Abalone.StructuralRound.z_ahj
#print axioms Abalone.StructuralRound.z_aij
#print axioms Abalone.StructuralRound.z_bcd
#print axioms Abalone.StructuralRound.z_bce
#print axioms Abalone.StructuralRound.z_bcf
#print axioms Abalone.StructuralRound.z_bcg
#print axioms Abalone.StructuralRound.z_bch
#print axioms Abalone.StructuralRound.z_bci
#print axioms Abalone.StructuralRound.z_bcj
#print axioms Abalone.StructuralRound.z_bde
#print axioms Abalone.StructuralRound.z_bdf
#print axioms Abalone.StructuralRound.z_bdg
#print axioms Abalone.StructuralRound.z_bdh
#print axioms Abalone.StructuralRound.z_bdi
#print axioms Abalone.StructuralRound.z_bdj
#print axioms Abalone.StructuralRound.z_bef
#print axioms Abalone.StructuralRound.z_beg
#print axioms Abalone.StructuralRound.z_beh
#print axioms Abalone.StructuralRound.z_bei
#print axioms Abalone.StructuralRound.z_bej
#print axioms Abalone.StructuralRound.z_bfg
#print axioms Abalone.StructuralRound.z_bfh
#print axioms Abalone.StructuralRound.z_bfi
#print axioms Abalone.StructuralRound.z_bfj
#print axioms Abalone.StructuralRound.z_bgh
#print axioms Abalone.StructuralRound.z_bgi
#print axioms Abalone.StructuralRound.z_bgj
#print axioms Abalone.StructuralRound.z_bhi
#print axioms Abalone.StructuralRound.z_bhj
#print axioms Abalone.StructuralRound.z_bij
#print axioms Abalone.StructuralRound.z_cde
#print axioms Abalone.StructuralRound.z_cdf
#print axioms Abalone.StructuralRound.z_cdg
#print axioms Abalone.StructuralRound.z_cdh
#print axioms Abalone.StructuralRound.z_cdi
#print axioms Abalone.StructuralRound.z_cdj
#print axioms Abalone.StructuralRound.z_cef
#print axioms Abalone.StructuralRound.z_ceg
#print axioms Abalone.StructuralRound.z_ceh
#print axioms Abalone.StructuralRound.z_cei
#print axioms Abalone.StructuralRound.z_cej
#print axioms Abalone.StructuralRound.z_cfg
#print axioms Abalone.StructuralRound.z_cfh
#print axioms Abalone.StructuralRound.z_cfi
#print axioms Abalone.StructuralRound.z_cfj
#print axioms Abalone.StructuralRound.z_cgh
#print axioms Abalone.StructuralRound.z_cgi
#print axioms Abalone.StructuralRound.z_cgj
#print axioms Abalone.StructuralRound.z_chi
#print axioms Abalone.StructuralRound.z_chj
#print axioms Abalone.StructuralRound.z_cij
#print axioms Abalone.StructuralRound.z_def
#print axioms Abalone.StructuralRound.z_deg
#print axioms Abalone.StructuralRound.z_deh
#print axioms Abalone.StructuralRound.z_dei
#print axioms Abalone.StructuralRound.z_dej
#print axioms Abalone.StructuralRound.z_dfg
#print axioms Abalone.StructuralRound.z_dfh
#print axioms Abalone.StructuralRound.z_dfi
#print axioms Abalone.StructuralRound.z_dfj
#print axioms Abalone.StructuralRound.z_dgh
#print axioms Abalone.StructuralRound.z_dgi
#print axioms Abalone.StructuralRound.z_dgj
#print axioms Abalone.StructuralRound.z_dhi
#print axioms Abalone.StructuralRound.z_dhj
#print axioms Abalone.StructuralRound.z_dij
#print axioms Abalone.StructuralRound.z_efg
#print axioms Abalone.StructuralRound.z_efh
#print axioms Abalone.StructuralRound.z_efi
#print axioms Abalone.StructuralRound.z_efj
#print axioms Abalone.StructuralRound.z_egh
#print axioms Abalone.StructuralRound.z_egi
#print axioms Abalone.StructuralRound.z_egj
#print axioms Abalone.StructuralRound.z_ehi
#print axioms Abalone.StructuralRound.z_ehj
#print axioms Abalone.StructuralRound.z_eij
#print axioms Abalone.StructuralRound.z_fgh
#print axioms Abalone.StructuralRound.z_fgi
#print axioms Abalone.StructuralRound.z_fgj
#print axioms Abalone.StructuralRound.z_fhi
#print axioms Abalone.StructuralRound.z_fhj
#print axioms Abalone.StructuralRound.z_fij
#print axioms Abalone.StructuralRound.z_ghi
#print axioms Abalone.StructuralRound.z_ghj
#print axioms Abalone.StructuralRound.z_gij
#print axioms Abalone.StructuralRound.z_hij
#print axioms Abalone.StructuralRound.z_all
#print axioms Abalone.StructuralRound.z_at
#print axioms Abalone.StructuralRound.z_draw
#print axioms Abalone.StructuralRound.trichotomy
-- proofs_v2 in the library (2026-11-29): the eight modules written to be followed by a person. Bases and gates, R's first move, the lower bound 12, E and B, S and the strong solution, the upper bound and the longest win.
#check @Abalone.RBaseGates.theorem_B
#check @Abalone.RBaseGates.theorem_G
#check @Abalone.RBaseGates.gate_nonloss
#check @Abalone.RBaseGates.gate_heights
#check @Abalone.RStartCentral.theorem_S
#check @Abalone.RStartCentral.nonloss
#check @Abalone.RStartCentral.handoff_by_seven
#check @Abalone.RStartOuter.theorem_S_outer
#check @Abalone.RStartOuter.theorem_S
#check @Abalone.RStartOuter.nonloss
#check @Abalone.RStartOuter.handoff_by_seven
#check @Abalone.LowerHuman.holdWith_sound
#check @Abalone.LowerHuman.v3_no_four
#check @Abalone.LowerHuman.v5_no_six
#check @Abalone.LowerHuman.h01_no_eleven
#check @Abalone.LowerHuman.h02_no_eleven
#check @Abalone.LowerHuman.h03_no_eleven
#check @Abalone.EBDefense.winWith_sound
#check @Abalone.EBDefense.e_direct
#check @Abalone.EBDefense.e_nonloss
#check @Abalone.EBDefense.ke_lost
#check @Abalone.EBDefense.e_dn
#check @Abalone.EBDefense.t11
#check @Abalone.EBDefense.bx_won
#check @Abalone.EBDefense.bx7_lost
#check @Abalone.EBDefense.b9
#check @Abalone.EBDefense.q_b
#check @Abalone.EBDefense.b_dn
#check @Abalone.SDefense.s_direct
#check @Abalone.SDefense.s_nonloss
#check @Abalone.SDefense.hl_lost
#check @Abalone.SDefense.hw_won
#check @Abalone.SDefense.dn_s
#check @Abalone.StrongHuman.W_win
#check @Abalone.StrongHuman.L_win
#check @Abalone.StrongHuman.W_not_L
#check @Abalone.StrongHuman.dn
#check @Abalone.StrongHuman.draw
#check @Abalone.StrongHuman.strong_solution
#check @Abalone.StrongHuman.exclusive
#check @Abalone.StrongHuman.allBoards_cover
#check @Abalone.StrongHuman.allBoards_nodup
#check @Abalone.StrongHuman.counts
#check @Abalone.StrongHuman.start_draw
#check @Abalone.UpperHuman.winIn_sound
#check @Abalone.UpperHuman.slow_c1
#check @Abalone.UpperHuman.q8
#check @Abalone.UpperHuman.W_win_eleven
#check @Abalone.UpperHuman.L_win_twelve
#check @Abalone.UpperHuman.all_wins_within_twelve
#check @Abalone.UpperHuman.root_exact
#check @Abalone.UpperHuman.twelve_needed
#check @Abalone.UpperHuman.maximum_twelve
#print axioms Abalone.RBaseGates.everyBoard_at
#print axioms Abalone.RBaseGates.tripleWords_eq
#print axioms Abalone.RBaseGates.c_abc
#print axioms Abalone.RBaseGates.c_abd
#print axioms Abalone.RBaseGates.c_abe
#print axioms Abalone.RBaseGates.c_abf
#print axioms Abalone.RBaseGates.c_abg
#print axioms Abalone.RBaseGates.c_abh
#print axioms Abalone.RBaseGates.c_abi
#print axioms Abalone.RBaseGates.c_abj
#print axioms Abalone.RBaseGates.c_acd
#print axioms Abalone.RBaseGates.c_ace
#print axioms Abalone.RBaseGates.c_acf
#print axioms Abalone.RBaseGates.c_acg
#print axioms Abalone.RBaseGates.c_ach
#print axioms Abalone.RBaseGates.c_aci
#print axioms Abalone.RBaseGates.c_acj
#print axioms Abalone.RBaseGates.c_ade
#print axioms Abalone.RBaseGates.c_adf
#print axioms Abalone.RBaseGates.c_adg
#print axioms Abalone.RBaseGates.c_adh
#print axioms Abalone.RBaseGates.c_adi
#print axioms Abalone.RBaseGates.c_adj
#print axioms Abalone.RBaseGates.c_aef
#print axioms Abalone.RBaseGates.c_aeg
#print axioms Abalone.RBaseGates.c_aeh
#print axioms Abalone.RBaseGates.c_aei
#print axioms Abalone.RBaseGates.c_aej
#print axioms Abalone.RBaseGates.c_afg
#print axioms Abalone.RBaseGates.c_afh
#print axioms Abalone.RBaseGates.c_afi
#print axioms Abalone.RBaseGates.c_afj
#print axioms Abalone.RBaseGates.c_agh
#print axioms Abalone.RBaseGates.c_agi
#print axioms Abalone.RBaseGates.c_agj
#print axioms Abalone.RBaseGates.c_ahi
#print axioms Abalone.RBaseGates.c_ahj
#print axioms Abalone.RBaseGates.c_aij
#print axioms Abalone.RBaseGates.c_bcd
#print axioms Abalone.RBaseGates.c_bce
#print axioms Abalone.RBaseGates.c_bcf
#print axioms Abalone.RBaseGates.c_bcg
#print axioms Abalone.RBaseGates.c_bch
#print axioms Abalone.RBaseGates.c_bci
#print axioms Abalone.RBaseGates.c_bcj
#print axioms Abalone.RBaseGates.c_bde
#print axioms Abalone.RBaseGates.c_bdf
#print axioms Abalone.RBaseGates.c_bdg
#print axioms Abalone.RBaseGates.c_bdh
#print axioms Abalone.RBaseGates.c_bdi
#print axioms Abalone.RBaseGates.c_bdj
#print axioms Abalone.RBaseGates.c_bef
#print axioms Abalone.RBaseGates.c_beg
#print axioms Abalone.RBaseGates.c_beh
#print axioms Abalone.RBaseGates.c_bei
#print axioms Abalone.RBaseGates.c_bej
#print axioms Abalone.RBaseGates.c_bfg
#print axioms Abalone.RBaseGates.c_bfh
#print axioms Abalone.RBaseGates.c_bfi
#print axioms Abalone.RBaseGates.c_bfj
#print axioms Abalone.RBaseGates.c_bgh
#print axioms Abalone.RBaseGates.c_bgi
#print axioms Abalone.RBaseGates.c_bgj
#print axioms Abalone.RBaseGates.c_bhi
#print axioms Abalone.RBaseGates.c_bhj
#print axioms Abalone.RBaseGates.c_bij
#print axioms Abalone.RBaseGates.c_cde
#print axioms Abalone.RBaseGates.c_cdf
#print axioms Abalone.RBaseGates.c_cdg
#print axioms Abalone.RBaseGates.c_cdh
#print axioms Abalone.RBaseGates.c_cdi
#print axioms Abalone.RBaseGates.c_cdj
#print axioms Abalone.RBaseGates.c_cef
#print axioms Abalone.RBaseGates.c_ceg
#print axioms Abalone.RBaseGates.c_ceh
#print axioms Abalone.RBaseGates.c_cei
#print axioms Abalone.RBaseGates.c_cej
#print axioms Abalone.RBaseGates.c_cfg
#print axioms Abalone.RBaseGates.c_cfh
#print axioms Abalone.RBaseGates.c_cfi
#print axioms Abalone.RBaseGates.c_cfj
#print axioms Abalone.RBaseGates.c_cgh
#print axioms Abalone.RBaseGates.c_cgi
#print axioms Abalone.RBaseGates.c_cgj
#print axioms Abalone.RBaseGates.c_chi
#print axioms Abalone.RBaseGates.c_chj
#print axioms Abalone.RBaseGates.c_cij
#print axioms Abalone.RBaseGates.c_def
#print axioms Abalone.RBaseGates.c_deg
#print axioms Abalone.RBaseGates.c_deh
#print axioms Abalone.RBaseGates.c_dei
#print axioms Abalone.RBaseGates.c_dej
#print axioms Abalone.RBaseGates.c_dfg
#print axioms Abalone.RBaseGates.c_dfh
#print axioms Abalone.RBaseGates.c_dfi
#print axioms Abalone.RBaseGates.c_dfj
#print axioms Abalone.RBaseGates.c_dgh
#print axioms Abalone.RBaseGates.c_dgi
#print axioms Abalone.RBaseGates.c_dgj
#print axioms Abalone.RBaseGates.c_dhi
#print axioms Abalone.RBaseGates.c_dhj
#print axioms Abalone.RBaseGates.c_dij
#print axioms Abalone.RBaseGates.c_efg
#print axioms Abalone.RBaseGates.c_efh
#print axioms Abalone.RBaseGates.c_efi
#print axioms Abalone.RBaseGates.c_efj
#print axioms Abalone.RBaseGates.c_egh
#print axioms Abalone.RBaseGates.c_egi
#print axioms Abalone.RBaseGates.c_egj
#print axioms Abalone.RBaseGates.c_ehi
#print axioms Abalone.RBaseGates.c_ehj
#print axioms Abalone.RBaseGates.c_eij
#print axioms Abalone.RBaseGates.c_fgh
#print axioms Abalone.RBaseGates.c_fgi
#print axioms Abalone.RBaseGates.c_fgj
#print axioms Abalone.RBaseGates.c_fhi
#print axioms Abalone.RBaseGates.c_fhj
#print axioms Abalone.RBaseGates.c_fij
#print axioms Abalone.RBaseGates.c_ghi
#print axioms Abalone.RBaseGates.c_ghj
#print axioms Abalone.RBaseGates.c_gij
#print axioms Abalone.RBaseGates.c_hij
#print axioms Abalone.RBaseGates.check_all
#print axioms Abalone.RBaseGates.level_guard
#print axioms Abalone.RBaseGates.guard_of_base
#print axioms Abalone.RBaseGates.level_base
#print axioms Abalone.RBaseGates.check_at
#print axioms Abalone.RBaseGates.ready_live
#print axioms Abalone.RBaseGates.ready_turn
#print axioms Abalone.RBaseGates.ready_target
#print axioms Abalone.RBaseGates.ready_mono
#print axioms Abalone.RBaseGates.gray_step
#print axioms Abalone.RBaseGates.rule_move
#print axioms Abalone.RBaseGates.chosen_legal
#print axioms Abalone.RBaseGates.w0_nonloss
#print axioms Abalone.RBaseGates.w1_nonloss
#print axioms Abalone.RBaseGates.exit_nonloss
#print axioms Abalone.RBaseGates.zero_lt
#print axioms Abalone.RBaseGates.baseH_ready
#print axioms Abalone.RBaseGates.base_target
#print axioms Abalone.RBaseGates.base_plays_rule
#print axioms Abalone.RBaseGates.base_nonloss
#print axioms Abalone.RBaseGates.theorem_B
#print axioms Abalone.RBaseGates.arrive_nonloss
#print axioms Abalone.RBaseGates.gateH_ready
#print axioms Abalone.RBaseGates.gate_target
#print axioms Abalone.RBaseGates.gate_plays_rule
#print axioms Abalone.RBaseGates.rank_gray
#print axioms Abalone.RBaseGates.rank_black
#print axioms Abalone.RBaseGates.gate_ranked
#print axioms Abalone.RBaseGates.theorem_G
#print axioms Abalone.RBaseGates.gate_nonloss
#print axioms Abalone.RBaseGates.gate_heights
#print axioms Abalone.RStartCentral.s_abc
#print axioms Abalone.RStartCentral.s_abd
#print axioms Abalone.RStartCentral.s_abe
#print axioms Abalone.RStartCentral.s_abf
#print axioms Abalone.RStartCentral.s_abg
#print axioms Abalone.RStartCentral.s_abh
#print axioms Abalone.RStartCentral.s_abi
#print axioms Abalone.RStartCentral.s_abj
#print axioms Abalone.RStartCentral.s_acd
#print axioms Abalone.RStartCentral.s_ace
#print axioms Abalone.RStartCentral.s_acf
#print axioms Abalone.RStartCentral.s_acg
#print axioms Abalone.RStartCentral.s_ach
#print axioms Abalone.RStartCentral.s_aci
#print axioms Abalone.RStartCentral.s_acj
#print axioms Abalone.RStartCentral.s_ade
#print axioms Abalone.RStartCentral.s_adf
#print axioms Abalone.RStartCentral.s_adg
#print axioms Abalone.RStartCentral.s_adh
#print axioms Abalone.RStartCentral.s_adi
#print axioms Abalone.RStartCentral.s_adj
#print axioms Abalone.RStartCentral.s_aef
#print axioms Abalone.RStartCentral.s_aeg
#print axioms Abalone.RStartCentral.s_aeh
#print axioms Abalone.RStartCentral.s_aei
#print axioms Abalone.RStartCentral.s_aej
#print axioms Abalone.RStartCentral.s_afg
#print axioms Abalone.RStartCentral.s_afh
#print axioms Abalone.RStartCentral.s_afi
#print axioms Abalone.RStartCentral.s_afj
#print axioms Abalone.RStartCentral.s_agh
#print axioms Abalone.RStartCentral.s_agi
#print axioms Abalone.RStartCentral.s_agj
#print axioms Abalone.RStartCentral.s_ahi
#print axioms Abalone.RStartCentral.s_ahj
#print axioms Abalone.RStartCentral.s_aij
#print axioms Abalone.RStartCentral.s_bcd
#print axioms Abalone.RStartCentral.s_bce
#print axioms Abalone.RStartCentral.s_bcf
#print axioms Abalone.RStartCentral.s_bcg
#print axioms Abalone.RStartCentral.s_bch
#print axioms Abalone.RStartCentral.s_bci
#print axioms Abalone.RStartCentral.s_bcj
#print axioms Abalone.RStartCentral.s_bde
#print axioms Abalone.RStartCentral.s_bdf
#print axioms Abalone.RStartCentral.s_bdg
#print axioms Abalone.RStartCentral.s_bdh
#print axioms Abalone.RStartCentral.s_bdi
#print axioms Abalone.RStartCentral.s_bdj
#print axioms Abalone.RStartCentral.s_bef
#print axioms Abalone.RStartCentral.s_beg
#print axioms Abalone.RStartCentral.s_beh
#print axioms Abalone.RStartCentral.s_bei
#print axioms Abalone.RStartCentral.s_bej
#print axioms Abalone.RStartCentral.s_bfg
#print axioms Abalone.RStartCentral.s_bfh
#print axioms Abalone.RStartCentral.s_bfi
#print axioms Abalone.RStartCentral.s_bfj
#print axioms Abalone.RStartCentral.s_bgh
#print axioms Abalone.RStartCentral.s_bgi
#print axioms Abalone.RStartCentral.s_bgj
#print axioms Abalone.RStartCentral.s_bhi
#print axioms Abalone.RStartCentral.s_bhj
#print axioms Abalone.RStartCentral.s_bij
#print axioms Abalone.RStartCentral.s_cde
#print axioms Abalone.RStartCentral.s_cdf
#print axioms Abalone.RStartCentral.s_cdg
#print axioms Abalone.RStartCentral.s_cdh
#print axioms Abalone.RStartCentral.s_cdi
#print axioms Abalone.RStartCentral.s_cdj
#print axioms Abalone.RStartCentral.s_cef
#print axioms Abalone.RStartCentral.s_ceg
#print axioms Abalone.RStartCentral.s_ceh
#print axioms Abalone.RStartCentral.s_cei
#print axioms Abalone.RStartCentral.s_cej
#print axioms Abalone.RStartCentral.s_cfg
#print axioms Abalone.RStartCentral.s_cfh
#print axioms Abalone.RStartCentral.s_cfi
#print axioms Abalone.RStartCentral.s_cfj
#print axioms Abalone.RStartCentral.s_cgh
#print axioms Abalone.RStartCentral.s_cgi
#print axioms Abalone.RStartCentral.s_cgj
#print axioms Abalone.RStartCentral.s_chi
#print axioms Abalone.RStartCentral.s_chj
#print axioms Abalone.RStartCentral.s_cij
#print axioms Abalone.RStartCentral.s_def
#print axioms Abalone.RStartCentral.s_deg
#print axioms Abalone.RStartCentral.s_deh
#print axioms Abalone.RStartCentral.s_dei
#print axioms Abalone.RStartCentral.s_dej
#print axioms Abalone.RStartCentral.s_dfg
#print axioms Abalone.RStartCentral.s_dfh
#print axioms Abalone.RStartCentral.s_dfi
#print axioms Abalone.RStartCentral.s_dfj
#print axioms Abalone.RStartCentral.s_dgh
#print axioms Abalone.RStartCentral.s_dgi
#print axioms Abalone.RStartCentral.s_dgj
#print axioms Abalone.RStartCentral.s_dhi
#print axioms Abalone.RStartCentral.s_dhj
#print axioms Abalone.RStartCentral.s_dij
#print axioms Abalone.RStartCentral.s_efg
#print axioms Abalone.RStartCentral.s_efh
#print axioms Abalone.RStartCentral.s_efi
#print axioms Abalone.RStartCentral.s_efj
#print axioms Abalone.RStartCentral.s_egh
#print axioms Abalone.RStartCentral.s_egi
#print axioms Abalone.RStartCentral.s_egj
#print axioms Abalone.RStartCentral.s_ehi
#print axioms Abalone.RStartCentral.s_ehj
#print axioms Abalone.RStartCentral.s_eij
#print axioms Abalone.RStartCentral.s_fgh
#print axioms Abalone.RStartCentral.s_fgi
#print axioms Abalone.RStartCentral.s_fgj
#print axioms Abalone.RStartCentral.s_fhi
#print axioms Abalone.RStartCentral.s_fhj
#print axioms Abalone.RStartCentral.s_fij
#print axioms Abalone.RStartCentral.s_ghi
#print axioms Abalone.RStartCentral.s_ghj
#print axioms Abalone.RStartCentral.s_gij
#print axioms Abalone.RStartCentral.s_hij
#print axioms Abalone.RStartCentral.startCheck_all
#print axioms Abalone.RStartCentral.start_checked
#print axioms Abalone.RStartCentral.start_good
#print axioms Abalone.RStartCentral.start_quiet
#print axioms Abalone.RStartCentral.start_move
#print axioms Abalone.RStartCentral.start_target
#print axioms Abalone.RStartCentral.theorem_S
#print axioms Abalone.RStartCentral.startChosen_legal
#print axioms Abalone.RStartCentral.start_after
#print axioms Abalone.RStartCentral.start_not_after
#print axioms Abalone.RStartCentral.start_plays_rule
#print axioms Abalone.RStartCentral.start_ranked
#print axioms Abalone.RStartCentral.arrival_safe
#print axioms Abalone.RStartCentral.reach_arrived
#print axioms Abalone.RStartCentral.later_safe
#print axioms Abalone.RStartCentral.strategy_safe
#print axioms Abalone.RStartCentral.first_move
#print axioms Abalone.RStartCentral.nonloss
#print axioms Abalone.RStartCentral.handoff_by_seven
#print axioms Abalone.RStartOuter.o_abc
#print axioms Abalone.RStartOuter.o_abd
#print axioms Abalone.RStartOuter.o_abe
#print axioms Abalone.RStartOuter.o_abf
#print axioms Abalone.RStartOuter.o_abg
#print axioms Abalone.RStartOuter.o_abh
#print axioms Abalone.RStartOuter.o_abi
#print axioms Abalone.RStartOuter.o_abj
#print axioms Abalone.RStartOuter.o_acd
#print axioms Abalone.RStartOuter.o_ace
#print axioms Abalone.RStartOuter.o_acf
#print axioms Abalone.RStartOuter.o_acg
#print axioms Abalone.RStartOuter.o_ach
#print axioms Abalone.RStartOuter.o_aci
#print axioms Abalone.RStartOuter.o_acj
#print axioms Abalone.RStartOuter.o_ade
#print axioms Abalone.RStartOuter.o_adf
#print axioms Abalone.RStartOuter.o_adg
#print axioms Abalone.RStartOuter.o_adh
#print axioms Abalone.RStartOuter.o_adi
#print axioms Abalone.RStartOuter.o_adj
#print axioms Abalone.RStartOuter.o_aef
#print axioms Abalone.RStartOuter.o_aeg
#print axioms Abalone.RStartOuter.o_aeh
#print axioms Abalone.RStartOuter.o_aei
#print axioms Abalone.RStartOuter.o_aej
#print axioms Abalone.RStartOuter.o_afg
#print axioms Abalone.RStartOuter.o_afh
#print axioms Abalone.RStartOuter.o_afi
#print axioms Abalone.RStartOuter.o_afj
#print axioms Abalone.RStartOuter.o_agh
#print axioms Abalone.RStartOuter.o_agi
#print axioms Abalone.RStartOuter.o_agj
#print axioms Abalone.RStartOuter.o_ahi
#print axioms Abalone.RStartOuter.o_ahj
#print axioms Abalone.RStartOuter.o_aij
#print axioms Abalone.RStartOuter.o_bcd
#print axioms Abalone.RStartOuter.o_bce
#print axioms Abalone.RStartOuter.o_bcf
#print axioms Abalone.RStartOuter.o_bcg
#print axioms Abalone.RStartOuter.o_bch
#print axioms Abalone.RStartOuter.o_bci
#print axioms Abalone.RStartOuter.o_bcj
#print axioms Abalone.RStartOuter.o_bde
#print axioms Abalone.RStartOuter.o_bdf
#print axioms Abalone.RStartOuter.o_bdg
#print axioms Abalone.RStartOuter.o_bdh
#print axioms Abalone.RStartOuter.o_bdi
#print axioms Abalone.RStartOuter.o_bdj
#print axioms Abalone.RStartOuter.o_bef
#print axioms Abalone.RStartOuter.o_beg
#print axioms Abalone.RStartOuter.o_beh
#print axioms Abalone.RStartOuter.o_bei
#print axioms Abalone.RStartOuter.o_bej
#print axioms Abalone.RStartOuter.o_bfg
#print axioms Abalone.RStartOuter.o_bfh
#print axioms Abalone.RStartOuter.o_bfi
#print axioms Abalone.RStartOuter.o_bfj
#print axioms Abalone.RStartOuter.o_bgh
#print axioms Abalone.RStartOuter.o_bgi
#print axioms Abalone.RStartOuter.o_bgj
#print axioms Abalone.RStartOuter.o_bhi
#print axioms Abalone.RStartOuter.o_bhj
#print axioms Abalone.RStartOuter.o_bij
#print axioms Abalone.RStartOuter.o_cde
#print axioms Abalone.RStartOuter.o_cdf
#print axioms Abalone.RStartOuter.o_cdg
#print axioms Abalone.RStartOuter.o_cdh
#print axioms Abalone.RStartOuter.o_cdi
#print axioms Abalone.RStartOuter.o_cdj
#print axioms Abalone.RStartOuter.o_cef
#print axioms Abalone.RStartOuter.o_ceg
#print axioms Abalone.RStartOuter.o_ceh
#print axioms Abalone.RStartOuter.o_cei
#print axioms Abalone.RStartOuter.o_cej
#print axioms Abalone.RStartOuter.o_cfg
#print axioms Abalone.RStartOuter.o_cfh
#print axioms Abalone.RStartOuter.o_cfi
#print axioms Abalone.RStartOuter.o_cfj
#print axioms Abalone.RStartOuter.o_cgh
#print axioms Abalone.RStartOuter.o_cgi
#print axioms Abalone.RStartOuter.o_cgj
#print axioms Abalone.RStartOuter.o_chi
#print axioms Abalone.RStartOuter.o_chj
#print axioms Abalone.RStartOuter.o_cij
#print axioms Abalone.RStartOuter.o_def
#print axioms Abalone.RStartOuter.o_deg
#print axioms Abalone.RStartOuter.o_deh
#print axioms Abalone.RStartOuter.o_dei
#print axioms Abalone.RStartOuter.o_dej
#print axioms Abalone.RStartOuter.o_dfg
#print axioms Abalone.RStartOuter.o_dfh
#print axioms Abalone.RStartOuter.o_dfi
#print axioms Abalone.RStartOuter.o_dfj
#print axioms Abalone.RStartOuter.o_dgh
#print axioms Abalone.RStartOuter.o_dgi
#print axioms Abalone.RStartOuter.o_dgj
#print axioms Abalone.RStartOuter.o_dhi
#print axioms Abalone.RStartOuter.o_dhj
#print axioms Abalone.RStartOuter.o_dij
#print axioms Abalone.RStartOuter.o_efg
#print axioms Abalone.RStartOuter.o_efh
#print axioms Abalone.RStartOuter.o_efi
#print axioms Abalone.RStartOuter.o_efj
#print axioms Abalone.RStartOuter.o_egh
#print axioms Abalone.RStartOuter.o_egi
#print axioms Abalone.RStartOuter.o_egj
#print axioms Abalone.RStartOuter.o_ehi
#print axioms Abalone.RStartOuter.o_ehj
#print axioms Abalone.RStartOuter.o_eij
#print axioms Abalone.RStartOuter.o_fgh
#print axioms Abalone.RStartOuter.o_fgi
#print axioms Abalone.RStartOuter.o_fgj
#print axioms Abalone.RStartOuter.o_fhi
#print axioms Abalone.RStartOuter.o_fhj
#print axioms Abalone.RStartOuter.o_fij
#print axioms Abalone.RStartOuter.o_ghi
#print axioms Abalone.RStartOuter.o_ghj
#print axioms Abalone.RStartOuter.o_gij
#print axioms Abalone.RStartOuter.o_hij
#print axioms Abalone.RStartOuter.outerCheck_all
#print axioms Abalone.RStartOuter.outer_checked
#print axioms Abalone.RStartOuter.outer_good
#print axioms Abalone.RStartOuter.outer_move
#print axioms Abalone.RStartOuter.outer_target
#print axioms Abalone.RStartOuter.theorem_S_outer
#print axioms Abalone.RStartOuter.first_checked
#print axioms Abalone.RStartOuter.theorem_S
#print axioms Abalone.RStartOuter.firstChosen_legal
#print axioms Abalone.RStartOuter.first_after
#print axioms Abalone.RStartOuter.first_not_after
#print axioms Abalone.RStartOuter.first_plays_rule
#print axioms Abalone.RStartOuter.first_ranked
#print axioms Abalone.RStartOuter.strategy_safe
#print axioms Abalone.RStartOuter.first_move
#print axioms Abalone.RStartOuter.nonloss
#print axioms Abalone.RStartOuter.handoff_by_seven
#print axioms Abalone.LowerHuman.GrayNoWin.zero
#print axioms Abalone.LowerHuman.GrayNoWin.down
#print axioms Abalone.LowerHuman.GrayNoWin.ended
#print axioms Abalone.LowerHuman.GrayNoWin.of_nonloss
#print axioms Abalone.LowerHuman.GrayNoWin.loser
#print axioms Abalone.LowerHuman.GrayNoWin.winner
#print axioms Abalone.LowerHuman.turn_after
#print axioms Abalone.LowerHuman.after_black
#print axioms Abalone.LowerHuman.black_one
#print axioms Abalone.LowerHuman.closes_nonloss
#print axioms Abalone.LowerHuman.holdG_sound_of
#print axioms Abalone.LowerHuman.holdWith_sound
#print axioms Abalone.LowerHuman.holdGWith_sound
#print axioms Abalone.LowerHuman.hold_sound
#print axioms Abalone.LowerHuman.holdG_sound
#print axioms Abalone.LowerHuman.v3_check
#print axioms Abalone.LowerHuman.v5_check
#print axioms Abalone.LowerHuman.h05_check
#print axioms Abalone.LowerHuman.h04_check
#print axioms Abalone.LowerHuman.roots_check
#print axioms Abalone.LowerHuman.v3_no_four
#print axioms Abalone.LowerHuman.v5_no_six
#print axioms Abalone.LowerHuman.h05_no_ten
#print axioms Abalone.LowerHuman.h04_no_ten
#print axioms Abalone.LowerHuman.h01_no_eleven
#print axioms Abalone.LowerHuman.h02_no_eleven
#print axioms Abalone.LowerHuman.h03_no_eleven
#print axioms Abalone.LowerHuman.rows_length
#print axioms Abalone.LowerHuman.moves_length
#print axioms Abalone.LowerHuman.moves_function
#print axioms Abalone.LowerHuman.moves_no_push
#print axioms Abalone.EBDefense.closes_nonloss
#print axioms Abalone.EBDefense.gray_closes_nonloss
#print axioms Abalone.EBDefense.no_winner
#print axioms Abalone.EBDefense.target_move
#print axioms Abalone.EBDefense.move_target
#print axioms Abalone.EBDefense.turn_after
#print axioms Abalone.EBDefense.nonloss_move
#print axioms Abalone.EBDefense.nonloss_all
#print axioms Abalone.EBDefense.w0_nonloss_any
#print axioms Abalone.EBDefense.blackAnswer_nonloss
#print axioms Abalone.EBDefense.grayAnswer_nonloss
#print axioms Abalone.EBDefense.exit_win
#print axioms Abalone.EBDefense.winWith_sound
#print axioms Abalone.EBDefense.quiet_lost
#print axioms Abalone.EBDefense.k_abc
#print axioms Abalone.EBDefense.k_abd
#print axioms Abalone.EBDefense.k_abe
#print axioms Abalone.EBDefense.k_abf
#print axioms Abalone.EBDefense.k_abg
#print axioms Abalone.EBDefense.k_abh
#print axioms Abalone.EBDefense.k_abi
#print axioms Abalone.EBDefense.k_abj
#print axioms Abalone.EBDefense.k_acd
#print axioms Abalone.EBDefense.k_ace
#print axioms Abalone.EBDefense.k_acf
#print axioms Abalone.EBDefense.k_acg
#print axioms Abalone.EBDefense.k_ach
#print axioms Abalone.EBDefense.k_aci
#print axioms Abalone.EBDefense.k_acj
#print axioms Abalone.EBDefense.k_ade
#print axioms Abalone.EBDefense.k_adf
#print axioms Abalone.EBDefense.k_adg
#print axioms Abalone.EBDefense.k_adh
#print axioms Abalone.EBDefense.k_adi
#print axioms Abalone.EBDefense.k_adj
#print axioms Abalone.EBDefense.k_aef
#print axioms Abalone.EBDefense.k_aeg
#print axioms Abalone.EBDefense.k_aeh
#print axioms Abalone.EBDefense.k_aei
#print axioms Abalone.EBDefense.k_aej
#print axioms Abalone.EBDefense.k_afg
#print axioms Abalone.EBDefense.k_afh
#print axioms Abalone.EBDefense.k_afi
#print axioms Abalone.EBDefense.k_afj
#print axioms Abalone.EBDefense.k_agh
#print axioms Abalone.EBDefense.k_agi
#print axioms Abalone.EBDefense.k_agj
#print axioms Abalone.EBDefense.k_ahi
#print axioms Abalone.EBDefense.k_ahj
#print axioms Abalone.EBDefense.k_aij
#print axioms Abalone.EBDefense.k_bcd
#print axioms Abalone.EBDefense.k_bce
#print axioms Abalone.EBDefense.k_bcf
#print axioms Abalone.EBDefense.k_bcg
#print axioms Abalone.EBDefense.k_bch
#print axioms Abalone.EBDefense.k_bci
#print axioms Abalone.EBDefense.k_bcj
#print axioms Abalone.EBDefense.k_bde
#print axioms Abalone.EBDefense.k_bdf
#print axioms Abalone.EBDefense.k_bdg
#print axioms Abalone.EBDefense.k_bdh
#print axioms Abalone.EBDefense.k_bdi
#print axioms Abalone.EBDefense.k_bdj
#print axioms Abalone.EBDefense.k_bef
#print axioms Abalone.EBDefense.k_beg
#print axioms Abalone.EBDefense.k_beh
#print axioms Abalone.EBDefense.k_bei
#print axioms Abalone.EBDefense.k_bej
#print axioms Abalone.EBDefense.k_bfg
#print axioms Abalone.EBDefense.k_bfh
#print axioms Abalone.EBDefense.k_bfi
#print axioms Abalone.EBDefense.k_bfj
#print axioms Abalone.EBDefense.k_bgh
#print axioms Abalone.EBDefense.k_bgi
#print axioms Abalone.EBDefense.k_bgj
#print axioms Abalone.EBDefense.k_bhi
#print axioms Abalone.EBDefense.k_bhj
#print axioms Abalone.EBDefense.k_bij
#print axioms Abalone.EBDefense.k_cde
#print axioms Abalone.EBDefense.k_cdf
#print axioms Abalone.EBDefense.k_cdg
#print axioms Abalone.EBDefense.k_cdh
#print axioms Abalone.EBDefense.k_cdi
#print axioms Abalone.EBDefense.k_cdj
#print axioms Abalone.EBDefense.k_cef
#print axioms Abalone.EBDefense.k_ceg
#print axioms Abalone.EBDefense.k_ceh
#print axioms Abalone.EBDefense.k_cei
#print axioms Abalone.EBDefense.k_cej
#print axioms Abalone.EBDefense.k_cfg
#print axioms Abalone.EBDefense.k_cfh
#print axioms Abalone.EBDefense.k_cfi
#print axioms Abalone.EBDefense.k_cfj
#print axioms Abalone.EBDefense.k_cgh
#print axioms Abalone.EBDefense.k_cgi
#print axioms Abalone.EBDefense.k_cgj
#print axioms Abalone.EBDefense.k_chi
#print axioms Abalone.EBDefense.k_chj
#print axioms Abalone.EBDefense.k_cij
#print axioms Abalone.EBDefense.k_def
#print axioms Abalone.EBDefense.k_deg
#print axioms Abalone.EBDefense.k_deh
#print axioms Abalone.EBDefense.k_dei
#print axioms Abalone.EBDefense.k_dej
#print axioms Abalone.EBDefense.k_dfg
#print axioms Abalone.EBDefense.k_dfh
#print axioms Abalone.EBDefense.k_dfi
#print axioms Abalone.EBDefense.k_dfj
#print axioms Abalone.EBDefense.k_dgh
#print axioms Abalone.EBDefense.k_dgi
#print axioms Abalone.EBDefense.k_dgj
#print axioms Abalone.EBDefense.k_dhi
#print axioms Abalone.EBDefense.k_dhj
#print axioms Abalone.EBDefense.k_dij
#print axioms Abalone.EBDefense.k_efg
#print axioms Abalone.EBDefense.k_efh
#print axioms Abalone.EBDefense.k_efi
#print axioms Abalone.EBDefense.k_efj
#print axioms Abalone.EBDefense.k_egh
#print axioms Abalone.EBDefense.k_egi
#print axioms Abalone.EBDefense.k_egj
#print axioms Abalone.EBDefense.k_ehi
#print axioms Abalone.EBDefense.k_ehj
#print axioms Abalone.EBDefense.k_eij
#print axioms Abalone.EBDefense.k_fgh
#print axioms Abalone.EBDefense.k_fgi
#print axioms Abalone.EBDefense.k_fgj
#print axioms Abalone.EBDefense.k_fhi
#print axioms Abalone.EBDefense.k_fhj
#print axioms Abalone.EBDefense.k_fij
#print axioms Abalone.EBDefense.k_ghi
#print axioms Abalone.EBDefense.k_ghj
#print axioms Abalone.EBDefense.k_gij
#print axioms Abalone.EBDefense.k_hij
#print axioms Abalone.EBDefense.check_all
#print axioms Abalone.EBDefense.all_at
#print axioms Abalone.EBDefense.e_at
#print axioms Abalone.EBDefense.ef_at
#print axioms Abalone.EBDefense.t11_at
#print axioms Abalone.EBDefense.qb_at
#print axioms Abalone.EBDefense.q_check
#print axioms Abalone.EBDefense.ke_check
#print axioms Abalone.EBDefense.hl_check
#print axioms Abalone.EBDefense.bx_check
#print axioms Abalone.EBDefense.nine_check
#print axioms Abalone.EBDefense.candidates_exact
#print axioms Abalone.EBDefense.candidates_split
#print axioms Abalone.EBDefense.tables_facts
#print axioms Abalone.EBDefense.q_lost
#print axioms Abalone.EBDefense.isE_parts
#print axioms Abalone.EBDefense.e_direct
#print axioms Abalone.EBDefense.eGood_nonloss
#print axioms Abalone.EBDefense.e_nonloss
#print axioms Abalone.EBDefense.ke_lost
#print axioms Abalone.EBDefense.hl_lost
#print axioms Abalone.EBDefense.centersEmpty_swap
#print axioms Abalone.EBDefense.e_dn
#print axioms Abalone.EBDefense.isB_parts
#print axioms Abalone.EBDefense.t11
#print axioms Abalone.EBDefense.bx_won
#print axioms Abalone.EBDefense.bx7_lost
#print axioms Abalone.EBDefense.b9
#print axioms Abalone.EBDefense.q_b
#print axioms Abalone.EBDefense.b_dn
#print axioms Abalone.SDefense.toBlack_turn
#print axioms Abalone.SDefense.toBlack_swap
#print axioms Abalone.SDefense.toBlack_first
#print axioms Abalone.SDefense.toBlack_second
#print axioms Abalone.SDefense.toBlack_live
#print axioms Abalone.SDefense.swap_win
#print axioms Abalone.SDefense.isS_parts
#print axioms Abalone.SDefense.k_abc
#print axioms Abalone.SDefense.k_abd
#print axioms Abalone.SDefense.k_abe
#print axioms Abalone.SDefense.k_abf
#print axioms Abalone.SDefense.k_abg
#print axioms Abalone.SDefense.k_abh
#print axioms Abalone.SDefense.k_abi
#print axioms Abalone.SDefense.k_abj
#print axioms Abalone.SDefense.k_acd
#print axioms Abalone.SDefense.k_ace
#print axioms Abalone.SDefense.k_acf
#print axioms Abalone.SDefense.k_acg
#print axioms Abalone.SDefense.k_ach
#print axioms Abalone.SDefense.k_aci
#print axioms Abalone.SDefense.k_acj
#print axioms Abalone.SDefense.k_ade
#print axioms Abalone.SDefense.k_adf
#print axioms Abalone.SDefense.k_adg
#print axioms Abalone.SDefense.k_adh
#print axioms Abalone.SDefense.k_adi
#print axioms Abalone.SDefense.k_adj
#print axioms Abalone.SDefense.k_aef
#print axioms Abalone.SDefense.k_aeg
#print axioms Abalone.SDefense.k_aeh
#print axioms Abalone.SDefense.k_aei
#print axioms Abalone.SDefense.k_aej
#print axioms Abalone.SDefense.k_afg
#print axioms Abalone.SDefense.k_afh
#print axioms Abalone.SDefense.k_afi
#print axioms Abalone.SDefense.k_afj
#print axioms Abalone.SDefense.k_agh
#print axioms Abalone.SDefense.k_agi
#print axioms Abalone.SDefense.k_agj
#print axioms Abalone.SDefense.k_ahi
#print axioms Abalone.SDefense.k_ahj
#print axioms Abalone.SDefense.k_aij
#print axioms Abalone.SDefense.k_bcd
#print axioms Abalone.SDefense.k_bce
#print axioms Abalone.SDefense.k_bcf
#print axioms Abalone.SDefense.k_bcg
#print axioms Abalone.SDefense.k_bch
#print axioms Abalone.SDefense.k_bci
#print axioms Abalone.SDefense.k_bcj
#print axioms Abalone.SDefense.k_bde
#print axioms Abalone.SDefense.k_bdf
#print axioms Abalone.SDefense.k_bdg
#print axioms Abalone.SDefense.k_bdh
#print axioms Abalone.SDefense.k_bdi
#print axioms Abalone.SDefense.k_bdj
#print axioms Abalone.SDefense.k_bef
#print axioms Abalone.SDefense.k_beg
#print axioms Abalone.SDefense.k_beh
#print axioms Abalone.SDefense.k_bei
#print axioms Abalone.SDefense.k_bej
#print axioms Abalone.SDefense.k_bfg
#print axioms Abalone.SDefense.k_bfh
#print axioms Abalone.SDefense.k_bfi
#print axioms Abalone.SDefense.k_bfj
#print axioms Abalone.SDefense.k_bgh
#print axioms Abalone.SDefense.k_bgi
#print axioms Abalone.SDefense.k_bgj
#print axioms Abalone.SDefense.k_bhi
#print axioms Abalone.SDefense.k_bhj
#print axioms Abalone.SDefense.k_bij
#print axioms Abalone.SDefense.k_cde
#print axioms Abalone.SDefense.k_cdf
#print axioms Abalone.SDefense.k_cdg
#print axioms Abalone.SDefense.k_cdh
#print axioms Abalone.SDefense.k_cdi
#print axioms Abalone.SDefense.k_cdj
#print axioms Abalone.SDefense.k_cef
#print axioms Abalone.SDefense.k_ceg
#print axioms Abalone.SDefense.k_ceh
#print axioms Abalone.SDefense.k_cei
#print axioms Abalone.SDefense.k_cej
#print axioms Abalone.SDefense.k_cfg
#print axioms Abalone.SDefense.k_cfh
#print axioms Abalone.SDefense.k_cfi
#print axioms Abalone.SDefense.k_cfj
#print axioms Abalone.SDefense.k_cgh
#print axioms Abalone.SDefense.k_cgi
#print axioms Abalone.SDefense.k_cgj
#print axioms Abalone.SDefense.k_chi
#print axioms Abalone.SDefense.k_chj
#print axioms Abalone.SDefense.k_cij
#print axioms Abalone.SDefense.k_def
#print axioms Abalone.SDefense.k_deg
#print axioms Abalone.SDefense.k_deh
#print axioms Abalone.SDefense.k_dei
#print axioms Abalone.SDefense.k_dej
#print axioms Abalone.SDefense.k_dfg
#print axioms Abalone.SDefense.k_dfh
#print axioms Abalone.SDefense.k_dfi
#print axioms Abalone.SDefense.k_dfj
#print axioms Abalone.SDefense.k_dgh
#print axioms Abalone.SDefense.k_dgi
#print axioms Abalone.SDefense.k_dgj
#print axioms Abalone.SDefense.k_dhi
#print axioms Abalone.SDefense.k_dhj
#print axioms Abalone.SDefense.k_dij
#print axioms Abalone.SDefense.k_efg
#print axioms Abalone.SDefense.k_efh
#print axioms Abalone.SDefense.k_efi
#print axioms Abalone.SDefense.k_efj
#print axioms Abalone.SDefense.k_egh
#print axioms Abalone.SDefense.k_egi
#print axioms Abalone.SDefense.k_egj
#print axioms Abalone.SDefense.k_ehi
#print axioms Abalone.SDefense.k_ehj
#print axioms Abalone.SDefense.k_eij
#print axioms Abalone.SDefense.k_fgh
#print axioms Abalone.SDefense.k_fgi
#print axioms Abalone.SDefense.k_fgj
#print axioms Abalone.SDefense.k_fhi
#print axioms Abalone.SDefense.k_fhj
#print axioms Abalone.SDefense.k_fij
#print axioms Abalone.SDefense.k_ghi
#print axioms Abalone.SDefense.k_ghj
#print axioms Abalone.SDefense.k_gij
#print axioms Abalone.SDefense.k_hij
#print axioms Abalone.SDefense.check_all
#print axioms Abalone.SDefense.s_at
#print axioms Abalone.SDefense.dns_at
#print axioms Abalone.SDefense.hl_check
#print axioms Abalone.SDefense.hw_check
#print axioms Abalone.SDefense.sq3_check
#print axioms Abalone.SDefense.dns_rows_check
#print axioms Abalone.SDefense.tables_facts
#print axioms Abalone.SDefense.s_direct
#print axioms Abalone.SDefense.sGood_nonloss
#print axioms Abalone.SDefense.s_nonloss
#print axioms Abalone.SDefense.hl_lost
#print axioms Abalone.SDefense.s_lost
#print axioms Abalone.SDefense.hw_won
#print axioms Abalone.SDefense.sq3_lost
#print axioms Abalone.SDefense.dn_s
#print axioms Abalone.SDefense.dn_s_rows
#print axioms Abalone.StrongHuman.W_swap
#print axioms Abalone.StrongHuman.L_swap
#print axioms Abalone.StrongHuman.t_abc
#print axioms Abalone.StrongHuman.k_abc_first
#print axioms Abalone.StrongHuman.k_abc_second
#print axioms Abalone.StrongHuman.t_abd
#print axioms Abalone.StrongHuman.k_abd_first
#print axioms Abalone.StrongHuman.k_abd_second
#print axioms Abalone.StrongHuman.t_abe
#print axioms Abalone.StrongHuman.k_abe_first
#print axioms Abalone.StrongHuman.k_abe_second
#print axioms Abalone.StrongHuman.t_abf
#print axioms Abalone.StrongHuman.k_abf_first
#print axioms Abalone.StrongHuman.k_abf_second
#print axioms Abalone.StrongHuman.t_abg
#print axioms Abalone.StrongHuman.k_abg_first
#print axioms Abalone.StrongHuman.k_abg_second
#print axioms Abalone.StrongHuman.t_abh
#print axioms Abalone.StrongHuman.k_abh_first
#print axioms Abalone.StrongHuman.k_abh_second
#print axioms Abalone.StrongHuman.t_abi
#print axioms Abalone.StrongHuman.k_abi_first
#print axioms Abalone.StrongHuman.k_abi_second
#print axioms Abalone.StrongHuman.t_abj
#print axioms Abalone.StrongHuman.k_abj_first
#print axioms Abalone.StrongHuman.k_abj_second
#print axioms Abalone.StrongHuman.t_acd
#print axioms Abalone.StrongHuman.k_acd_first
#print axioms Abalone.StrongHuman.k_acd_second
#print axioms Abalone.StrongHuman.t_ace
#print axioms Abalone.StrongHuman.k_ace_first
#print axioms Abalone.StrongHuman.k_ace_second
#print axioms Abalone.StrongHuman.t_acf
#print axioms Abalone.StrongHuman.k_acf_first
#print axioms Abalone.StrongHuman.k_acf_second
#print axioms Abalone.StrongHuman.t_acg
#print axioms Abalone.StrongHuman.k_acg_first
#print axioms Abalone.StrongHuman.k_acg_second
#print axioms Abalone.StrongHuman.t_ach
#print axioms Abalone.StrongHuman.k_ach_first
#print axioms Abalone.StrongHuman.k_ach_second
#print axioms Abalone.StrongHuman.t_aci
#print axioms Abalone.StrongHuman.k_aci_first
#print axioms Abalone.StrongHuman.k_aci_second
#print axioms Abalone.StrongHuman.t_acj
#print axioms Abalone.StrongHuman.k_acj_first
#print axioms Abalone.StrongHuman.k_acj_second
#print axioms Abalone.StrongHuman.t_ade
#print axioms Abalone.StrongHuman.k_ade_first
#print axioms Abalone.StrongHuman.k_ade_second
#print axioms Abalone.StrongHuman.t_adf
#print axioms Abalone.StrongHuman.k_adf_first
#print axioms Abalone.StrongHuman.k_adf_second
#print axioms Abalone.StrongHuman.t_adg
#print axioms Abalone.StrongHuman.k_adg_first
#print axioms Abalone.StrongHuman.k_adg_second
#print axioms Abalone.StrongHuman.t_adh
#print axioms Abalone.StrongHuman.k_adh_first
#print axioms Abalone.StrongHuman.k_adh_second
#print axioms Abalone.StrongHuman.t_adi
#print axioms Abalone.StrongHuman.k_adi_first
#print axioms Abalone.StrongHuman.k_adi_second
#print axioms Abalone.StrongHuman.t_adj
#print axioms Abalone.StrongHuman.k_adj_first
#print axioms Abalone.StrongHuman.k_adj_second
#print axioms Abalone.StrongHuman.t_aef
#print axioms Abalone.StrongHuman.k_aef_first
#print axioms Abalone.StrongHuman.k_aef_second
#print axioms Abalone.StrongHuman.t_aeg
#print axioms Abalone.StrongHuman.k_aeg_first
#print axioms Abalone.StrongHuman.k_aeg_second
#print axioms Abalone.StrongHuman.t_aeh
#print axioms Abalone.StrongHuman.k_aeh_first
#print axioms Abalone.StrongHuman.k_aeh_second
#print axioms Abalone.StrongHuman.t_aei
#print axioms Abalone.StrongHuman.k_aei_first
#print axioms Abalone.StrongHuman.k_aei_second
#print axioms Abalone.StrongHuman.t_aej
#print axioms Abalone.StrongHuman.k_aej_first
#print axioms Abalone.StrongHuman.k_aej_second
#print axioms Abalone.StrongHuman.t_afg
#print axioms Abalone.StrongHuman.k_afg_first
#print axioms Abalone.StrongHuman.k_afg_second
#print axioms Abalone.StrongHuman.t_afh
#print axioms Abalone.StrongHuman.k_afh_first
#print axioms Abalone.StrongHuman.k_afh_second
#print axioms Abalone.StrongHuman.t_afi
#print axioms Abalone.StrongHuman.k_afi_first
#print axioms Abalone.StrongHuman.k_afi_second
#print axioms Abalone.StrongHuman.t_afj
#print axioms Abalone.StrongHuman.k_afj_first
#print axioms Abalone.StrongHuman.k_afj_second
#print axioms Abalone.StrongHuman.t_agh
#print axioms Abalone.StrongHuman.k_agh_first
#print axioms Abalone.StrongHuman.k_agh_second
#print axioms Abalone.StrongHuman.t_agi
#print axioms Abalone.StrongHuman.k_agi_first
#print axioms Abalone.StrongHuman.k_agi_second
#print axioms Abalone.StrongHuman.t_agj
#print axioms Abalone.StrongHuman.k_agj_first
#print axioms Abalone.StrongHuman.k_agj_second
#print axioms Abalone.StrongHuman.t_ahi
#print axioms Abalone.StrongHuman.k_ahi_first
#print axioms Abalone.StrongHuman.k_ahi_second
#print axioms Abalone.StrongHuman.t_ahj
#print axioms Abalone.StrongHuman.k_ahj_first
#print axioms Abalone.StrongHuman.k_ahj_second
#print axioms Abalone.StrongHuman.t_aij
#print axioms Abalone.StrongHuman.k_aij_first
#print axioms Abalone.StrongHuman.k_aij_second
#print axioms Abalone.StrongHuman.t_bcd
#print axioms Abalone.StrongHuman.k_bcd_first
#print axioms Abalone.StrongHuman.k_bcd_second
#print axioms Abalone.StrongHuman.t_bce
#print axioms Abalone.StrongHuman.k_bce_first
#print axioms Abalone.StrongHuman.k_bce_second
#print axioms Abalone.StrongHuman.t_bcf
#print axioms Abalone.StrongHuman.k_bcf_first
#print axioms Abalone.StrongHuman.k_bcf_second
#print axioms Abalone.StrongHuman.t_bcg
#print axioms Abalone.StrongHuman.k_bcg_first
#print axioms Abalone.StrongHuman.k_bcg_second
#print axioms Abalone.StrongHuman.t_bch
#print axioms Abalone.StrongHuman.k_bch_first
#print axioms Abalone.StrongHuman.k_bch_second
#print axioms Abalone.StrongHuman.t_bci
#print axioms Abalone.StrongHuman.k_bci_first
#print axioms Abalone.StrongHuman.k_bci_second
#print axioms Abalone.StrongHuman.t_bcj
#print axioms Abalone.StrongHuman.k_bcj_first
#print axioms Abalone.StrongHuman.k_bcj_second
#print axioms Abalone.StrongHuman.t_bde
#print axioms Abalone.StrongHuman.k_bde_first
#print axioms Abalone.StrongHuman.k_bde_second
#print axioms Abalone.StrongHuman.t_bdf
#print axioms Abalone.StrongHuman.k_bdf_first
#print axioms Abalone.StrongHuman.k_bdf_second
#print axioms Abalone.StrongHuman.t_bdg
#print axioms Abalone.StrongHuman.k_bdg_first
#print axioms Abalone.StrongHuman.k_bdg_second
#print axioms Abalone.StrongHuman.t_bdh
#print axioms Abalone.StrongHuman.k_bdh_first
#print axioms Abalone.StrongHuman.k_bdh_second
#print axioms Abalone.StrongHuman.t_bdi
#print axioms Abalone.StrongHuman.k_bdi_first
#print axioms Abalone.StrongHuman.k_bdi_second
#print axioms Abalone.StrongHuman.t_bdj
#print axioms Abalone.StrongHuman.k_bdj_first
#print axioms Abalone.StrongHuman.k_bdj_second
#print axioms Abalone.StrongHuman.t_bef
#print axioms Abalone.StrongHuman.k_bef_first
#print axioms Abalone.StrongHuman.k_bef_second
#print axioms Abalone.StrongHuman.t_beg
#print axioms Abalone.StrongHuman.k_beg_first
#print axioms Abalone.StrongHuman.k_beg_second
#print axioms Abalone.StrongHuman.t_beh
#print axioms Abalone.StrongHuman.k_beh_first
#print axioms Abalone.StrongHuman.k_beh_second
#print axioms Abalone.StrongHuman.t_bei
#print axioms Abalone.StrongHuman.k_bei_first
#print axioms Abalone.StrongHuman.k_bei_second
#print axioms Abalone.StrongHuman.t_bej
#print axioms Abalone.StrongHuman.k_bej_first
#print axioms Abalone.StrongHuman.k_bej_second
#print axioms Abalone.StrongHuman.t_bfg
#print axioms Abalone.StrongHuman.k_bfg_first
#print axioms Abalone.StrongHuman.k_bfg_second
#print axioms Abalone.StrongHuman.t_bfh
#print axioms Abalone.StrongHuman.k_bfh_first
#print axioms Abalone.StrongHuman.k_bfh_second
#print axioms Abalone.StrongHuman.t_bfi
#print axioms Abalone.StrongHuman.k_bfi_first
#print axioms Abalone.StrongHuman.k_bfi_second
#print axioms Abalone.StrongHuman.t_bfj
#print axioms Abalone.StrongHuman.k_bfj_first
#print axioms Abalone.StrongHuman.k_bfj_second
#print axioms Abalone.StrongHuman.t_bgh
#print axioms Abalone.StrongHuman.k_bgh_first
#print axioms Abalone.StrongHuman.k_bgh_second
#print axioms Abalone.StrongHuman.t_bgi
#print axioms Abalone.StrongHuman.k_bgi_first
#print axioms Abalone.StrongHuman.k_bgi_second
#print axioms Abalone.StrongHuman.t_bgj
#print axioms Abalone.StrongHuman.k_bgj_first
#print axioms Abalone.StrongHuman.k_bgj_second
#print axioms Abalone.StrongHuman.t_bhi
#print axioms Abalone.StrongHuman.k_bhi_first
#print axioms Abalone.StrongHuman.k_bhi_second
#print axioms Abalone.StrongHuman.t_bhj
#print axioms Abalone.StrongHuman.k_bhj_first
#print axioms Abalone.StrongHuman.k_bhj_second
#print axioms Abalone.StrongHuman.t_bij
#print axioms Abalone.StrongHuman.k_bij_first
#print axioms Abalone.StrongHuman.k_bij_second
#print axioms Abalone.StrongHuman.t_cde
#print axioms Abalone.StrongHuman.k_cde_first
#print axioms Abalone.StrongHuman.k_cde_second
#print axioms Abalone.StrongHuman.t_cdf
#print axioms Abalone.StrongHuman.k_cdf_first
#print axioms Abalone.StrongHuman.k_cdf_second
#print axioms Abalone.StrongHuman.t_cdg
#print axioms Abalone.StrongHuman.k_cdg_first
#print axioms Abalone.StrongHuman.k_cdg_second
#print axioms Abalone.StrongHuman.t_cdh
#print axioms Abalone.StrongHuman.k_cdh_first
#print axioms Abalone.StrongHuman.k_cdh_second
#print axioms Abalone.StrongHuman.t_cdi
#print axioms Abalone.StrongHuman.k_cdi_first
#print axioms Abalone.StrongHuman.k_cdi_second
#print axioms Abalone.StrongHuman.t_cdj
#print axioms Abalone.StrongHuman.k_cdj_first
#print axioms Abalone.StrongHuman.k_cdj_second
#print axioms Abalone.StrongHuman.t_cef
#print axioms Abalone.StrongHuman.k_cef_first
#print axioms Abalone.StrongHuman.k_cef_second
#print axioms Abalone.StrongHuman.t_ceg
#print axioms Abalone.StrongHuman.k_ceg_first
#print axioms Abalone.StrongHuman.k_ceg_second
#print axioms Abalone.StrongHuman.t_ceh
#print axioms Abalone.StrongHuman.k_ceh_first
#print axioms Abalone.StrongHuman.k_ceh_second
#print axioms Abalone.StrongHuman.t_cei
#print axioms Abalone.StrongHuman.k_cei_first
#print axioms Abalone.StrongHuman.k_cei_second
#print axioms Abalone.StrongHuman.t_cej
#print axioms Abalone.StrongHuman.k_cej_first
#print axioms Abalone.StrongHuman.k_cej_second
#print axioms Abalone.StrongHuman.t_cfg
#print axioms Abalone.StrongHuman.k_cfg_first
#print axioms Abalone.StrongHuman.k_cfg_second
#print axioms Abalone.StrongHuman.t_cfh
#print axioms Abalone.StrongHuman.k_cfh_first
#print axioms Abalone.StrongHuman.k_cfh_second
#print axioms Abalone.StrongHuman.t_cfi
#print axioms Abalone.StrongHuman.k_cfi_first
#print axioms Abalone.StrongHuman.k_cfi_second
#print axioms Abalone.StrongHuman.t_cfj
#print axioms Abalone.StrongHuman.k_cfj_first
#print axioms Abalone.StrongHuman.k_cfj_second
#print axioms Abalone.StrongHuman.t_cgh
#print axioms Abalone.StrongHuman.k_cgh_first
#print axioms Abalone.StrongHuman.k_cgh_second
#print axioms Abalone.StrongHuman.t_cgi
#print axioms Abalone.StrongHuman.k_cgi_first
#print axioms Abalone.StrongHuman.k_cgi_second
#print axioms Abalone.StrongHuman.t_cgj
#print axioms Abalone.StrongHuman.k_cgj_first
#print axioms Abalone.StrongHuman.k_cgj_second
#print axioms Abalone.StrongHuman.t_chi
#print axioms Abalone.StrongHuman.k_chi_first
#print axioms Abalone.StrongHuman.k_chi_second
#print axioms Abalone.StrongHuman.t_chj
#print axioms Abalone.StrongHuman.k_chj_first
#print axioms Abalone.StrongHuman.k_chj_second
#print axioms Abalone.StrongHuman.t_cij
#print axioms Abalone.StrongHuman.k_cij_first
#print axioms Abalone.StrongHuman.k_cij_second
#print axioms Abalone.StrongHuman.t_def
#print axioms Abalone.StrongHuman.k_def_first
#print axioms Abalone.StrongHuman.k_def_second
#print axioms Abalone.StrongHuman.t_deg
#print axioms Abalone.StrongHuman.k_deg_first
#print axioms Abalone.StrongHuman.k_deg_second
#print axioms Abalone.StrongHuman.t_deh
#print axioms Abalone.StrongHuman.k_deh_first
#print axioms Abalone.StrongHuman.k_deh_second
#print axioms Abalone.StrongHuman.t_dei
#print axioms Abalone.StrongHuman.k_dei_first
#print axioms Abalone.StrongHuman.k_dei_second
#print axioms Abalone.StrongHuman.t_dej
#print axioms Abalone.StrongHuman.k_dej_first
#print axioms Abalone.StrongHuman.k_dej_second
#print axioms Abalone.StrongHuman.t_dfg
#print axioms Abalone.StrongHuman.k_dfg_first
#print axioms Abalone.StrongHuman.k_dfg_second
#print axioms Abalone.StrongHuman.t_dfh
#print axioms Abalone.StrongHuman.k_dfh_first
#print axioms Abalone.StrongHuman.k_dfh_second
#print axioms Abalone.StrongHuman.t_dfi
#print axioms Abalone.StrongHuman.k_dfi_first
#print axioms Abalone.StrongHuman.k_dfi_second
#print axioms Abalone.StrongHuman.t_dfj
#print axioms Abalone.StrongHuman.k_dfj_first
#print axioms Abalone.StrongHuman.k_dfj_second
#print axioms Abalone.StrongHuman.t_dgh
#print axioms Abalone.StrongHuman.k_dgh_first
#print axioms Abalone.StrongHuman.k_dgh_second
#print axioms Abalone.StrongHuman.t_dgi
#print axioms Abalone.StrongHuman.k_dgi_first
#print axioms Abalone.StrongHuman.k_dgi_second
#print axioms Abalone.StrongHuman.t_dgj
#print axioms Abalone.StrongHuman.k_dgj_first
#print axioms Abalone.StrongHuman.k_dgj_second
#print axioms Abalone.StrongHuman.t_dhi
#print axioms Abalone.StrongHuman.k_dhi_first
#print axioms Abalone.StrongHuman.k_dhi_second
#print axioms Abalone.StrongHuman.t_dhj
#print axioms Abalone.StrongHuman.k_dhj_first
#print axioms Abalone.StrongHuman.k_dhj_second
#print axioms Abalone.StrongHuman.t_dij
#print axioms Abalone.StrongHuman.k_dij_first
#print axioms Abalone.StrongHuman.k_dij_second
#print axioms Abalone.StrongHuman.t_efg
#print axioms Abalone.StrongHuman.k_efg_first
#print axioms Abalone.StrongHuman.k_efg_second
#print axioms Abalone.StrongHuman.t_efh
#print axioms Abalone.StrongHuman.k_efh_first
#print axioms Abalone.StrongHuman.k_efh_second
#print axioms Abalone.StrongHuman.t_efi
#print axioms Abalone.StrongHuman.k_efi_first
#print axioms Abalone.StrongHuman.k_efi_second
#print axioms Abalone.StrongHuman.t_efj
#print axioms Abalone.StrongHuman.k_efj_first
#print axioms Abalone.StrongHuman.k_efj_second
#print axioms Abalone.StrongHuman.t_egh
#print axioms Abalone.StrongHuman.k_egh_first
#print axioms Abalone.StrongHuman.k_egh_second
#print axioms Abalone.StrongHuman.t_egi
#print axioms Abalone.StrongHuman.k_egi_first
#print axioms Abalone.StrongHuman.k_egi_second
#print axioms Abalone.StrongHuman.t_egj
#print axioms Abalone.StrongHuman.k_egj_first
#print axioms Abalone.StrongHuman.k_egj_second
#print axioms Abalone.StrongHuman.t_ehi
#print axioms Abalone.StrongHuman.k_ehi_first
#print axioms Abalone.StrongHuman.k_ehi_second
#print axioms Abalone.StrongHuman.t_ehj
#print axioms Abalone.StrongHuman.k_ehj_first
#print axioms Abalone.StrongHuman.k_ehj_second
#print axioms Abalone.StrongHuman.t_eij
#print axioms Abalone.StrongHuman.k_eij_first
#print axioms Abalone.StrongHuman.k_eij_second
#print axioms Abalone.StrongHuman.t_fgh
#print axioms Abalone.StrongHuman.k_fgh_first
#print axioms Abalone.StrongHuman.k_fgh_second
#print axioms Abalone.StrongHuman.t_fgi
#print axioms Abalone.StrongHuman.k_fgi_first
#print axioms Abalone.StrongHuman.k_fgi_second
#print axioms Abalone.StrongHuman.t_fgj
#print axioms Abalone.StrongHuman.k_fgj_first
#print axioms Abalone.StrongHuman.k_fgj_second
#print axioms Abalone.StrongHuman.t_fhi
#print axioms Abalone.StrongHuman.k_fhi_first
#print axioms Abalone.StrongHuman.k_fhi_second
#print axioms Abalone.StrongHuman.t_fhj
#print axioms Abalone.StrongHuman.k_fhj_first
#print axioms Abalone.StrongHuman.k_fhj_second
#print axioms Abalone.StrongHuman.t_fij
#print axioms Abalone.StrongHuman.k_fij_first
#print axioms Abalone.StrongHuman.k_fij_second
#print axioms Abalone.StrongHuman.t_ghi
#print axioms Abalone.StrongHuman.k_ghi_first
#print axioms Abalone.StrongHuman.k_ghi_second
#print axioms Abalone.StrongHuman.t_ghj
#print axioms Abalone.StrongHuman.k_ghj_first
#print axioms Abalone.StrongHuman.k_ghj_second
#print axioms Abalone.StrongHuman.t_gij
#print axioms Abalone.StrongHuman.k_gij_first
#print axioms Abalone.StrongHuman.k_gij_second
#print axioms Abalone.StrongHuman.t_hij
#print axioms Abalone.StrongHuman.k_hij_first
#print axioms Abalone.StrongHuman.k_hij_second
#print axioms Abalone.StrongHuman.check_trans
#print axioms Abalone.StrongHuman.trans_at
#print axioms Abalone.StrongHuman.kind_A
#print axioms Abalone.StrongHuman.kind_B
#print axioms Abalone.StrongHuman.kind_E
#print axioms Abalone.StrongHuman.kind_of_empty
#print axioms Abalone.StrongHuman.isB_of
#print axioms Abalone.StrongHuman.isS_of
#print axioms Abalone.StrongHuman.isE_of
#print axioms Abalone.StrongHuman.winAt_low
#print axioms Abalone.StrongHuman.lossAt_low
#print axioms Abalone.StrongHuman.swap_parts
#print axioms Abalone.StrongHuman.not_second
#print axioms Abalone.StrongHuman.dead_immediate
#print axioms Abalone.StrongHuman.move_into
#print axioms Abalone.StrongHuman.lossB_sound
#print axioms Abalone.StrongHuman.winA_sound
#print axioms Abalone.StrongHuman.lossA_sound
#print axioms Abalone.StrongHuman.winB_sound
#print axioms Abalone.StrongHuman.winS_sound
#print axioms Abalone.StrongHuman.lossS_sound
#print axioms Abalone.StrongHuman.winLow_sound
#print axioms Abalone.StrongHuman.lossLow_sound
#print axioms Abalone.StrongHuman.winN_sound
#print axioms Abalone.StrongHuman.lossN_sound
#print axioms Abalone.StrongHuman.lossMid_sound
#print axioms Abalone.StrongHuman.winE_sound
#print axioms Abalone.StrongHuman.winAt_sound
#print axioms Abalone.StrongHuman.lossAt_sound
#print axioms Abalone.StrongHuman.swap_first
#print axioms Abalone.StrongHuman.W_win
#print axioms Abalone.StrongHuman.L_win
#print axioms Abalone.StrongHuman.W_finite
#print axioms Abalone.StrongHuman.L_finite
#print axioms Abalone.StrongHuman.W_not_L
#print axioms Abalone.StrongHuman.winAt_imm
#print axioms Abalone.StrongHuman.W_of_immediate
#print axioms Abalone.StrongHuman.dn_black
#print axioms Abalone.StrongHuman.dn
#print axioms Abalone.StrongHuman.boundary
#print axioms Abalone.StrongHuman.W_false
#print axioms Abalone.StrongHuman.L_false
#print axioms Abalone.StrongHuman.Zp_of
#print axioms Abalone.StrongHuman.Zp_swap
#print axioms Abalone.StrongHuman.keep_black
#print axioms Abalone.StrongHuman.keep
#print axioms Abalone.StrongHuman.draw
#print axioms Abalone.StrongHuman.strong_solution
#print axioms Abalone.StrongHuman.exclusive
#print axioms Abalone.StrongHuman.allBoards_live
#print axioms Abalone.StrongHuman.foldl_step
#print axioms Abalone.StrongHuman.tally_eq
#print axioms Abalone.StrongHuman.count_flat
#print axioms Abalone.StrongHuman.sums
#print axioms Abalone.StrongHuman.allBoards_length
#print axioms Abalone.StrongHuman.counts
#print axioms Abalone.StrongHuman.triples_nodup
#print axioms Abalone.StrongHuman.nodup_flatMap_key
#print axioms Abalone.StrongHuman.mem_boardsTurn
#print axioms Abalone.StrongHuman.boardsTurn_nodup
#print axioms Abalone.StrongHuman.boardsOf_nodup
#print axioms Abalone.StrongHuman.allBoards_nodup
#print axioms Abalone.StrongHuman.allBoards_cover
#print axioms Abalone.StrongHuman.start_check
#print axioms Abalone.StrongHuman.start_draw
#print axioms Abalone.StrongHuman.L_of_E
#print axioms Abalone.StrongHuman.le_old
#print axioms Abalone.UpperHuman.owner_to_move_table
#print axioms Abalone.UpperHuman.owner_waiting_table
#print axioms Abalone.UpperHuman.w0_one
#print axioms Abalone.UpperHuman.closeIn_sound
#print axioms Abalone.UpperHuman.winIn_sound
#print axioms Abalone.UpperHuman.quietIn_sound
#print axioms Abalone.UpperHuman.k_abc
#print axioms Abalone.UpperHuman.k_abd
#print axioms Abalone.UpperHuman.k_abe
#print axioms Abalone.UpperHuman.k_abf
#print axioms Abalone.UpperHuman.k_abg
#print axioms Abalone.UpperHuman.k_abh
#print axioms Abalone.UpperHuman.k_abi
#print axioms Abalone.UpperHuman.k_abj
#print axioms Abalone.UpperHuman.k_acd
#print axioms Abalone.UpperHuman.k_ace
#print axioms Abalone.UpperHuman.k_acf
#print axioms Abalone.UpperHuman.k_acg
#print axioms Abalone.UpperHuman.k_ach
#print axioms Abalone.UpperHuman.k_aci
#print axioms Abalone.UpperHuman.k_acj
#print axioms Abalone.UpperHuman.k_ade
#print axioms Abalone.UpperHuman.k_adf
#print axioms Abalone.UpperHuman.k_adg
#print axioms Abalone.UpperHuman.k_adh
#print axioms Abalone.UpperHuman.k_adi
#print axioms Abalone.UpperHuman.k_adj
#print axioms Abalone.UpperHuman.k_aef
#print axioms Abalone.UpperHuman.k_aeg
#print axioms Abalone.UpperHuman.k_aeh
#print axioms Abalone.UpperHuman.k_aei
#print axioms Abalone.UpperHuman.k_aej
#print axioms Abalone.UpperHuman.k_afg
#print axioms Abalone.UpperHuman.k_afh
#print axioms Abalone.UpperHuman.k_afi
#print axioms Abalone.UpperHuman.k_afj
#print axioms Abalone.UpperHuman.k_agh
#print axioms Abalone.UpperHuman.k_agi
#print axioms Abalone.UpperHuman.k_agj
#print axioms Abalone.UpperHuman.k_ahi
#print axioms Abalone.UpperHuman.k_ahj
#print axioms Abalone.UpperHuman.k_aij
#print axioms Abalone.UpperHuman.k_bcd
#print axioms Abalone.UpperHuman.k_bce
#print axioms Abalone.UpperHuman.k_bcf
#print axioms Abalone.UpperHuman.k_bcg
#print axioms Abalone.UpperHuman.k_bch
#print axioms Abalone.UpperHuman.k_bci
#print axioms Abalone.UpperHuman.k_bcj
#print axioms Abalone.UpperHuman.k_bde
#print axioms Abalone.UpperHuman.k_bdf
#print axioms Abalone.UpperHuman.k_bdg
#print axioms Abalone.UpperHuman.k_bdh
#print axioms Abalone.UpperHuman.k_bdi
#print axioms Abalone.UpperHuman.k_bdj
#print axioms Abalone.UpperHuman.k_bef
#print axioms Abalone.UpperHuman.k_beg
#print axioms Abalone.UpperHuman.k_beh
#print axioms Abalone.UpperHuman.k_bei
#print axioms Abalone.UpperHuman.k_bej
#print axioms Abalone.UpperHuman.k_bfg
#print axioms Abalone.UpperHuman.k_bfh
#print axioms Abalone.UpperHuman.k_bfi
#print axioms Abalone.UpperHuman.k_bfj
#print axioms Abalone.UpperHuman.k_bgh
#print axioms Abalone.UpperHuman.k_bgi
#print axioms Abalone.UpperHuman.k_bgj
#print axioms Abalone.UpperHuman.k_bhi
#print axioms Abalone.UpperHuman.k_bhj
#print axioms Abalone.UpperHuman.k_bij
#print axioms Abalone.UpperHuman.k_cde
#print axioms Abalone.UpperHuman.k_cdf
#print axioms Abalone.UpperHuman.k_cdg
#print axioms Abalone.UpperHuman.k_cdh
#print axioms Abalone.UpperHuman.k_cdi
#print axioms Abalone.UpperHuman.k_cdj
#print axioms Abalone.UpperHuman.k_cef
#print axioms Abalone.UpperHuman.k_ceg
#print axioms Abalone.UpperHuman.k_ceh
#print axioms Abalone.UpperHuman.k_cei
#print axioms Abalone.UpperHuman.k_cej
#print axioms Abalone.UpperHuman.k_cfg
#print axioms Abalone.UpperHuman.k_cfh
#print axioms Abalone.UpperHuman.k_cfi
#print axioms Abalone.UpperHuman.k_cfj
#print axioms Abalone.UpperHuman.k_cgh
#print axioms Abalone.UpperHuman.k_cgi
#print axioms Abalone.UpperHuman.k_cgj
#print axioms Abalone.UpperHuman.k_chi
#print axioms Abalone.UpperHuman.k_chj
#print axioms Abalone.UpperHuman.k_cij
#print axioms Abalone.UpperHuman.k_def
#print axioms Abalone.UpperHuman.k_deg
#print axioms Abalone.UpperHuman.k_deh
#print axioms Abalone.UpperHuman.k_dei
#print axioms Abalone.UpperHuman.k_dej
#print axioms Abalone.UpperHuman.k_dfg
#print axioms Abalone.UpperHuman.k_dfh
#print axioms Abalone.UpperHuman.k_dfi
#print axioms Abalone.UpperHuman.k_dfj
#print axioms Abalone.UpperHuman.k_dgh
#print axioms Abalone.UpperHuman.k_dgi
#print axioms Abalone.UpperHuman.k_dgj
#print axioms Abalone.UpperHuman.k_dhi
#print axioms Abalone.UpperHuman.k_dhj
#print axioms Abalone.UpperHuman.k_dij
#print axioms Abalone.UpperHuman.k_efg
#print axioms Abalone.UpperHuman.k_efh
#print axioms Abalone.UpperHuman.k_efi
#print axioms Abalone.UpperHuman.k_efj
#print axioms Abalone.UpperHuman.k_egh
#print axioms Abalone.UpperHuman.k_egi
#print axioms Abalone.UpperHuman.k_egj
#print axioms Abalone.UpperHuman.k_ehi
#print axioms Abalone.UpperHuman.k_ehj
#print axioms Abalone.UpperHuman.k_eij
#print axioms Abalone.UpperHuman.k_fgh
#print axioms Abalone.UpperHuman.k_fgi
#print axioms Abalone.UpperHuman.k_fgj
#print axioms Abalone.UpperHuman.k_fhi
#print axioms Abalone.UpperHuman.k_fhj
#print axioms Abalone.UpperHuman.k_fij
#print axioms Abalone.UpperHuman.k_ghi
#print axioms Abalone.UpperHuman.k_ghj
#print axioms Abalone.UpperHuman.k_gij
#print axioms Abalone.UpperHuman.k_hij
#print axioms Abalone.UpperHuman.check_all
#print axioms Abalone.UpperHuman.up_at
#print axioms Abalone.UpperHuman.slow_at
#print axioms Abalone.UpperHuman.q8_at
#print axioms Abalone.UpperHuman.wq_at
#print axioms Abalone.UpperHuman.nx_at
#print axioms Abalone.UpperHuman.eb_at
#print axioms Abalone.UpperHuman.small_q_check
#print axioms Abalone.UpperHuman.qstar_check
#print axioms Abalone.UpperHuman.bx_within_check
#print axioms Abalone.UpperHuman.sd_q_check
#print axioms Abalone.UpperHuman.hl_within_check
#print axioms Abalone.UpperHuman.hw_within_check
#print axioms Abalone.UpperHuman.qp_check
#print axioms Abalone.UpperHuman.nx_check
#print axioms Abalone.UpperHuman.eb_check
#print axioms Abalone.UpperHuman.qe_check
#print axioms Abalone.UpperHuman.bypass_qe
#print axioms Abalone.UpperHuman.tables_facts
#print axioms Abalone.UpperHuman.slow_c1
#print axioms Abalone.UpperHuman.q8
#print axioms Abalone.UpperHuman.bx_nine
#print axioms Abalone.UpperHuman.bx_seven
#print axioms Abalone.UpperHuman.bx7_two
#print axioms Abalone.UpperHuman.hl_ten
#print axioms Abalone.UpperHuman.hl_eight
#print axioms Abalone.UpperHuman.hw_nine
#print axioms Abalone.UpperHuman.eb_eleven
#print axioms Abalone.UpperHuman.nine_le_budgetS
#print axioms Abalone.UpperHuman.budgetS_le
#print axioms Abalone.UpperHuman.budgetS_out
#print axioms Abalone.UpperHuman.budgetS_in
#print axioms Abalone.UpperHuman.ten_le_budgetN
#print axioms Abalone.UpperHuman.budgetN_le
#print axioms Abalone.UpperHuman.budgetN_out
#print axioms Abalone.UpperHuman.budgetN_in
#print axioms Abalone.UpperHuman.quiet_A
#print axioms Abalone.UpperHuman.winA_seven
#print axioms Abalone.UpperHuman.winB_nine
#print axioms Abalone.UpperHuman.lossB_two
#print axioms Abalone.UpperHuman.winS_within
#print axioms Abalone.UpperHuman.lossS_ten
#print axioms Abalone.UpperHuman.winLow_within
#print axioms Abalone.UpperHuman.lossLow_ten
#print axioms Abalone.UpperHuman.winN_eleven
#print axioms Abalone.UpperHuman.lossN_within
#print axioms Abalone.UpperHuman.lossMid_within
#print axioms Abalone.UpperHuman.winE_eleven
#print axioms Abalone.UpperHuman.winAt_eleven
#print axioms Abalone.UpperHuman.W_win_eleven
#print axioms Abalone.UpperHuman.ke_twelve
#print axioms Abalone.UpperHuman.lossAt_twelve
#print axioms Abalone.UpperHuman.L_win_twelve
#print axioms Abalone.UpperHuman.winner_unique
#print axioms Abalone.UpperHuman.all_wins_within_twelve
#print axioms Abalone.UpperHuman.roots_L
#print axioms Abalone.UpperHuman.root_exact
#print axioms Abalone.UpperHuman.twelve_needed
#print axioms Abalone.UpperHuman.maximum_twelve
