#!/usr/bin/env python3
"""Standalone audit and multi-kernel replay verifier for the KKMS Lean 4 formalization.

Checks source hygiene (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`,
`unsafe`, or `@[implemented_by]`/`@[extern]`), runs `lake --wfail build KKMS`,
verifies `#print axioms` for every headline theorem and rfl spec-gate, exports the closed
proof terms via `leanexport`, audits the NDJSON export closure, and replays it independently
through `leanchecker`, `leanchecker-paranoid`, optional `leanchecker --fresh`, and `nanoda_bin`.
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
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "KKMS.MainTheorem"
EXPORT_TARGETS = (
    "KKMS.MainTheorem.theorem1_1_strictOre",
    "KKMS.MainTheorem.theorem1_1_existence",
    "KKMS.MainTheorem.corollary1_4_cliqueFactor",
    "KKMS.MainTheorem.corollary1_5_digraphOHS1",
    "KKMS.MainTheorem.proposition1_6_sharpness",
    "KKMS.MainTheorem.proposition7_10_limitExample",
    "KKMS.MainTheorem.theorem9_1_imbalance",
    "KKMS.MainTheorem.theorem1_3_construction",
    "KKMS.MainTheorem.theorem1_2_decision_of_kkOre",
    "KKMS.MainTheorem.theorem1_1_strictOre_rfl",
    "KKMS.MainTheorem.theorem1_1_existence_rfl",
    "KKMS.MainTheorem.corollary1_4_cliqueFactor_rfl",
    "KKMS.MainTheorem.corollary1_5_digraphOHS1_rfl",
    "KKMS.MainTheorem.proposition1_6_sharpness_rfl",
    "KKMS.MainTheorem.proposition7_10_limitExample_rfl",
    "KKMS.MainTheorem.theorem9_1_imbalance_rfl",
    "KKMS.MainTheorem.theorem1_3_construction_rfl",
    "KKMS.MainTheorem.theorem1_2_decision_of_kkOre_rfl",
    "KKMS.MainTheorem.theorem1_2_decision",
    "KKMS.MainTheorem.theorem1_2_decision_rfl",
    "KKMS.MainTheorem.theorem1_1_strictOreSpace",
    "KKMS.MainTheorem.theorem1_1_strictOreSpace_rfl",
    "KKMS.MainTheorem.corollary1_2_cliqueFactorSpace",
    "KKMS.MainTheorem.corollary1_2_cliqueFactorSpace_rfl",
    "KKMS.MainTheorem.corollary1_3_digraphOHS1",
    "KKMS.MainTheorem.corollary1_3_digraphOHS1_rfl",
    "KKMS.MainTheorem.proposition1_4_sharpness",
    "KKMS.MainTheorem.proposition1_4_sharpness_rfl",
    "KKMS.MainTheorem.theorem1_5_linear_decision",
    "KKMS.MainTheorem.theorem1_5_linear_decision_rfl",
    "KKMS.MainTheorem.proposition8_10_limitExample",
    "KKMS.MainTheorem.proposition8_10_limitExample_rfl",
    "KKMS.MainTheorem.theorem1_6_compensationStages",
    "KKMS.MainTheorem.theorem1_6_compensationStages_rfl",
    "KKMS.MainTheorem.theorem1_7_reductionChain",
    "KKMS.MainTheorem.theorem1_7_reductionChain_rfl",
    "KKMS.MainTheorem.theorem1_8_fixedDecision",
    "KKMS.MainTheorem.theorem1_8_fixedDecision_rfl",
    "KKMS.MainTheorem.theorem1_7_componentConstruction",
    "KKMS.MainTheorem.theorem1_7_componentConstruction_rfl",
    "KKMS.MainTheorem.theorem1_7_componentReport",
    "KKMS.MainTheorem.theorem1_7_componentReport_rfl",
    "KKMS.MainTheorem.theorem1_6_compensationSearch",
    "KKMS.MainTheorem.theorem1_6_compensationSearch_rfl",
    "KKMS.MainTheorem.verified_bundle",
    "KKOre.kierstead_kostochka_ore",
    "KKMS.admissible_equitable",
    "KKMS.EqualityDecision.hereditary",
    "KKMS.EqualityDecision.obstruction_iff",
    "KKMS.Compact.scan_spec",
    "KKMS.Compact.padding_degree",
    "KKMS.Compact.padding_le",
    "KKMS.Compact.incidence_original",
    "KKMS.Compact.originalRow_spec",
    "KKMS.Compact.originalRow_total",
    "KKMS.Compact.frontier_slots",
    "KKMS.Compact.frontier_disjoint",
    "KKMS.ShortStack.init",
    "KKMS.ShortStack.miss",
    "KKMS.ShortStack.refresh",
    "KKMS.weighted_short_rounds",
    "KKMS.strictOreColor_weighted",
    "KKMS.StrictSpaceCost.indexed_bound",
    "KKMS.backEdgeCount",
    "KKMS.Linear.local_probes",
    "KKMS.Linear.pivots_spec",
    "KKMS.Linear.finish_spec",
    "KKMS.Linear.components_spec",
    "KKMS.Linear.classify_eq",
    "KKMS.Linear.rigidity_spec",
    "KKMS.Linear.decision_spec",
    "KKMS.SwitchRadius.replay",
    "KKMS.SwitchRadius.radius",
    "KKMS.SwitchRadius.search_size",
    "KKMS.Compensation.block_size",
    "KKMS.Compensation.square_size",
    "KKMS.Compensation.descent_bound",
    "KKMS.Compensation.stages",
    "KKMS.ReductionChain.base_sound",
    "KKMS.ReductionChain.immediate",
    "KKMS.ReductionChain.padded_spec",
    "KKMS.ReductionChain.construct_spec",
    "KKMS.DenseLift.assign_spec",
    "KKMS.DenseLift.common",
    "KKMS.LeafRouting.redirect_spec",
    "KKMS.LeafRouting.leaves",
    "KKMS.FixedCounting.queue_impossible",
    "KKMS.FixedCounting.payments",
    "KKMS.FixedCounting.certificate",
    "KKMS.FixedCounting.pressure",
    "KKMS.FixedCounting.potential_bound",
    "KKMS.FixedCounting.strict_descent",
    "KKMS.FixedCounting.replay_progress",
    "KKMS.FixedCounting.payment_sum",
    "KKMS.FixedCounting.two_helpers",
    "KKMS.FixedCounting.many_helpers",
    "KKMS.FixedSchedule.geometric",
    "KKMS.FixedSchedule.CallTree.cost",
    "KKMS.FixedSchedule.CallTree.fixed_bounds",
    "KKMS.FixedSchedule.palette_depth",
    "KKMS.FixedPalette.balanced_exception",
    "KKMS.FixedPalette.direct",
    "KKMS.SwitchRadius.test_spec",
    "KKMS.SwitchRadius.trace_of_success",
    "KKMS.SwitchRadius.search_spec",
    "KKMS.ShortStack.hit",
    "KKMS.ShortStack.complete",
    "KKMS.ShortStack.inspect_spec",
    "KKMS.ShortStack.push_bound",
    "KKMS.ShortStack.exchange",
    "KKMS.PortTrials.used_edge",
    "KKMS.PortTrials.third",
    "KKMS.PortTrials.second",
    "KKMS.PortTrials.select_spec",
    "KKMS.PortTrials.largeTrial_spec",
    "KKMS.MixedConstruction.cap",
    "KKMS.MixedConstruction.peelFour_spec",
    "KKMS.MixedConstruction.four_components",
    "KKMS.MixedConstruction.includes_chain",
    "KKMS.MixedConstruction.construct_spec",
    "KKMS.Linear.report_spec",
    "KKMS.Compact.read_row",
    "KKMS.Compact.shared_capacity",
    "KKMS.Compact.index_slots",
    "KKMS.Compact.rootNode_eq",
    "KKMS.indexedColor_eq",
    "KKMS.Compact.incidence_slots",
    "KKMS.Compact.workspace",
    "KKMS.StageSearch.portTest_spec",
    "KKMS.StageSearch.switches_spec",
    "KKMS.StageSearch.local_states",
    "KKMS.StageSearch.descend_spec",
    "KKMS.StageSearch.initial",
    "KKMS.StageSearch.budget",
    "KKMS.StageSearch.solve_spec",
    "KKMS.FixedSchedule.halving",
    "KKMS.FixedSchedule.cutoff",
    "KKMS.FixedSchedule.logarithmic_depth",
    "KKMS.FixedSchedule.CallTree.connected_cost",
    "KKMS.FixedSchedule.CallTree.connected_bound",
    "KKMS.MainTheorem.theorem1_7_soloFive",
    "KKMS.MainTheorem.theorem1_7_soloFive_rfl",
    "KKMS.MainTheorem.theorem1_8_accessPhase",
    "KKMS.MainTheorem.theorem1_8_accessPhase_rfl",
    "KKMS.MainTheorem.theorem1_8_contactMatching",
    "KKMS.MainTheorem.theorem1_8_contactMatching_rfl",
    "KKMS.HelperChoice.root_mem",
    "KKMS.HelperChoice.row_bound",
    "KKMS.HelperChoice.select_spec",
    "KKMS.HelperChoice.exposed_count",
    "KKMS.HelperChoice.helper_spec",
    "KKMS.HelperChoice.conflicts_spec",
    "KKMS.ExposureQueue.seed",
    "KKMS.ExposureQueue.patch",
    "KKMS.ExposureQueue.step",
    "KKMS.ExposureQueue.exhausted",
    "KKMS.ExposureQueue.search_spec",
    "KKMS.ExposureQueue.maximum",
    "KKMS.ExposureQueue.loop_spec",
    "KKMS.ExposureQueue.solve_spec",
    "KKMS.ExposureQueue.doubles_spec",
    "KKMS.ShortStack.rows_eq",
    "KKMS.ShortStack.enqueue_spec",
    "KKMS.ShortStack.remainder",
    "KKMS.ShortStack.beginInterval",
    "KKMS.ShortStack.Account.finish",
    "KKMS.ShortStack.Account.advance",
    "KKMS.ShortStack.Account.single",
    "KKMS.ShortStack.Account.inspect_bounds",
    "KKMS.ShortStack.Account.triple",
    "KKMS.cutSearchStep_short_spec",
    "KKMS.cutSearchLoop_spec",
    "KKMS.runCutSearch_spec",
    "KKMS.unaryChild",
    "KKMS.binaryChildren",
    "KKMS.strictNode_spec",
    "KKMS.strictOreSpace_spec",
    "KKMS.place_spec",
    "KKMS.Compact.visit_inv",
    "KKMS.Compact.execution_space",
    "KKMS.Imbalance.atCenter_sound",
    "KKMS.Imbalance.missing_none",
    "KKMS.Imbalance.center_none",
    "KKMS.ImbalanceRegular.regular_counts",
    "KKMS.LargeBlocks.probe_spec",
    "KKMS.LargeBlocks.front_spec",
    "KKMS.LargeBlocks.blocks",
    "KKMS.LargeBlocks.closed_mutual",
    "KKMS.LargeBlocks.lost",
    "KKMS.LargeBlocks.contact_spec",
    "KKMS.LargeBlocks.overlap_spec",
    "KKMS.LargeBlocks.switch_spec",
    "KKMS.LargeBlocks.large_spec",
    "KKMS.LargeBlocks.start_spec",
    "KKMS.DenseLift.restore_counted",
    "KKMS.DenseLift.restore_spec",
    "KKMS.PortWalk.walk_spec",
    "KKMS.PortWalk.start_spec",
    "KKMS.PortWalk.writes_bound",
    "KKMS.PortWalk.separate_eq",
    "KKMS.SquareSearch.first_eq",
    "KKMS.SquareSearch.first_bound",
    "KKMS.SquareSearch.run_eq",
    "KKMS.SquareSearch.visits",
    "KKMS.PathIndex.fill_spec",
    "KKMS.PathIndex.location_spec",
    "KKMS.PathIndex.rotate_eq",
    "KKMS.PathIndex.shift_eq",
    "KKMS.CycleSearch.trace_spec",
    "KKMS.CycleSearch.writes_bound",
    "KKMS.CycleSearch.index_bound",
    "KKMS.CycleSearch.turn_spec",
    "KKMS.CycleSearch.run_spec",
    "KKMS.CycleSearch.work_bound",
    "KKMS.FixedPhase.shift_spec",
    "KKMS.FixedPhase.contacts",
    "KKMS.FixedPhase.size",
    "KKMS.FixedPhase.capacity",
    "KKMS.FixedPhase.induced_degree",
    "KKMS.FixedPhase.labels",
    "KKMS.FixedPhase.route_eq",
    "KKMS.FixedPhase.route_spec",
    "KKMS.FixedPhase.stalled",
    "KKMS.AccessTree.edge_iff",
    "KKMS.AccessTree.build_spec",
    "KKMS.AccessTree.valid",
    "KKMS.AccessTree.terminal_spec",
    "KKMS.RepairFour.soloExit_spec",
    "KKMS.SoloFive.pair_spec",
    "KKMS.SoloFive.child",
    "KKMS.SoloFive.repair_spec",
    "KKMS.SoloFive.one",
    "KKMS.Insertion.five_spec",
    "KKMS.Insertion.improve_spec",
    "KKMS.DirectDeparture.extend_spec",
    "KKMS.DirectDeparture.three_spec",
    "KKMS.DirectDeparture.fourFrom_spec",
    "KKMS.DirectDeparture.fiveFrom_spec",
    "KKMS.DirectDeparture.attempt_spec",
    "KKMS.DirectDeparture.three_complete",
    "KKMS.DirectDeparture.fourFrom_complete",
    "KKMS.DirectDeparture.fiveFrom_complete",
    "KKMS.Insertion.firstPass_spec",
    "KKMS.Insertion.advance_spec",
    "KKMS.Insertion.loop_spec",
    "KKMS.Insertion.edge_count",
    "KKMS.Insertion.run_spec",
    "KKMS.Insertion.subgraph",
    "KKMS.Insertion.prefix_spec",
    "KKMS.Insertion.four_complete",
    "KKMS.Insertion.trace_bound",
    "KKMS.Insertion.trace_prefix",
    "KKMS.Insertion.trace_depth",
    "KKMS.ContactRows.group_spec",
    "KKMS.ContactRows.read",
    "KKMS.ContactRows.total",
    "KKMS.ContactRows.contacts",
    "KKMS.ContactRows.double",
    "KKMS.ContactRows.missing_eq",
    "KKMS.ContactRows.incoming_eq",
    "KKMS.ContactRows.outgoing_eq",
    "KKMS.ContactRows.center_eq",
    "KKMS.ContactRows.indexed_eq",
    "KKMS.ContactRows.start_eq",
    "KKMS.CutBuckets.advanceLow_eq",
    "KKMS.CutBuckets.mark_spec",
    "KKMS.CutBuckets.batch_spec",
    "KKMS.buildReservation_of_batch",
    "KKMS.CutBuckets.changed_bound",
    "KKMS.CutBuckets.rekey_eq",
    "KKMS.CutBuckets.advance_eq",
    "KKMS.CutBuckets.all_length",
    "KKMS.CutBuckets.cover",
    "KKMS.ComponentVolumes.powers",
    "KKMS.ComponentVolumes.component_edges",
    "KKMS.ComponentVolumes.weighted_lists",
    "KKMS.ResidualChain.finish_spec",
    "KKMS.ResidualChain.solve_spec",
    "KKMS.ResidualChain.padded_spec",
    "KKMS.ResidualChain.piece_spec",
    "KKMS.MixedConstruction.continueChain_spec",
    "KKMS.MainTheorem.theorem1_1_strictOreRAM",
    "KKMS.MainTheorem.theorem1_1_strictOreRAM_rfl",
    "KKMS.MainTheorem.theorem1_6_compensationRAM",
    "KKMS.MainTheorem.theorem1_6_compensationRAM_rfl",
    "KKMS.MainTheorem.theorem1_7_fullConstruction",
    "KKMS.MainTheorem.theorem1_7_fullConstruction_rfl",
    "KKMS.MainTheorem.theorem1_7_dynamicChainConstruction",
    "KKMS.MainTheorem.theorem1_7_dynamicChainConstruction_rfl",
    "KKMS.MainTheorem.theorem1_8_fullConstruction",
    "KKMS.MainTheorem.theorem1_8_fullConstruction_rfl",
    "KKMS.MainTheorem.theorem1_8_scheduledConstruction",
    "KKMS.MainTheorem.theorem1_8_scheduledConstruction_rfl",
    "KKMS.MainTheorem.theorem1_1_strictOreOp",
    "KKMS.MainTheorem.theorem1_1_strictOreOp_rfl",
    "KKMS.MainTheorem.corollary1_2_cliqueFactorOp",
    "KKMS.MainTheorem.corollary1_2_cliqueFactorOp_rfl",
    "KKMS.MainTheorem.corollary1_3_digraphOHS1Op",
    "KKMS.MainTheorem.corollary1_3_digraphOHS1Op_rfl",
    "KKMS.MainTheorem.theorem1_5_linearDecisionOp",
    "KKMS.MainTheorem.theorem1_5_linearDecisionOp_rfl",
    "KKMS.MainTheorem.theorem1_6_compensationLinearOp",
    "KKMS.MainTheorem.theorem1_6_compensationLinearOp_rfl",
    "KKMS.MainTheorem.theorem1_7_fullConstructionOp",
    "KKMS.MainTheorem.theorem1_7_fullConstructionOp_rfl",
    "KKMS.MainTheorem.theorem1_7_dynamicChainOp",
    "KKMS.MainTheorem.theorem1_7_dynamicChainOp_rfl",
    "KKMS.MainTheorem.theorem1_8_fixedPaletteOp",
    "KKMS.MainTheorem.theorem1_8_fixedPaletteOp_rfl",
    "KKMS.MainTheorem.theorem1_9_smallOrderOp",
    "KKMS.MainTheorem.theorem1_9_smallOrderOp_rfl",
    "KKMS.MainTheorem.theorem1_9_sparseHeavyOp",
    "KKMS.MainTheorem.theorem1_9_sparseHeavyOp_rfl",
    "KKMS.MainTheorem.theorem1_9_edgeCorollaryOp",
    "KKMS.MainTheorem.theorem1_9_edgeCorollaryOp_rfl",
    "KKMS.MainTheorem.lemma10_1_loadOp",
    "KKMS.MainTheorem.lemma10_1_loadOp_rfl",
    "KKMS.MainTheorem.lemma10_2_threeShiftOp",
    "KKMS.MainTheorem.lemma10_2_threeShiftOp_rfl",
    "KKMS.MainTheorem.lemma8_1_linearPairOp",
    "KKMS.MainTheorem.lemma8_1_linearPairOp_rfl",
    "KKMS.MainTheorem.lemma8_5_moveHoleOp",
    "KKMS.MainTheorem.lemma8_5_moveHoleOp_rfl",
    "KKMS.StrictRAM.liveWords_at_visit",
    "KKMS.StrictRAM.ramWork_bound",
    "KKMS.StrictRAM.strictOreRAM_spec",
    "KKMS.StrictOp.strictOreOp_spec",
    "KKMS.DigraphOp.cliqueFactorOp_spec",
    "KKMS.DigraphOp.reorderLoop_validReorderSeq",
    "KKMS.DigraphOp.digraphOp_spec",
    "KKMS.DigraphOp.totalBackArcs_twoGroupInitOrd_le_sum_mu",
    "KKMS.DigraphOp.sum_mu_lt_two_kn",
    "KKMS.LinearOp.decisionOp_spec",
    "KKMS.CompensationRAM.LiveLayout.liveWords_eq_budget",
    "KKMS.CompensationRAM.LiveLayout.liveWords_quadratic",
    "KKMS.CompensationRAM.ramOps_bound",
    "KKMS.CompensationRAM.compensationRAM_spec",
    "KKMS.CompensationLinear.SparseLiveLayout.linear_space",
    "KKMS.CompensationLinear.compensationOp_spec",
    "KKMS.LinearPairAndHole.moveHoleAny_spec",
    "KKMS.LinearPairAndHole.moveHoleAnyOp_spec",
    "KKMS.LinearPairAndHole.linearPairOp_spec",
    "KKMS.LinearPairAndHole.ValidShiftSeq_displaced_card_le",
    "KKMS.LinearPairAndHole.threeShiftSearch_spec",
    "KKMS.LinearPairAndHole.threeShiftOp_spec",
    "KKMS.LinearPairAndHole.tripleSharp_spec",
    "KKMS.Section10.solveLoadOp_spec",
    "KKMS.Section10.solveTailSmallOp_spec",
    "KKMS.Section10.solveTailSparseOp_spec",
    "KKMS.Section10.solveTailSparseOp_edge_corollary",
    "KKMS.FourOreClean.solveOneAccFourOre",
    "KKMS.FourOreCleanTwo.cleanAllFourA2",
    "KKMS.FourOreTwoPayer.solveTwoAccFourOre",
    "KKMS.FourOreOnePayer.solveThreeAccFourOre",
    "KKMS.FourOreOnePayer.repairNearFourOre",
    "KKMS.FourOreOnePayer.solveResidualFourOre_exists",
    "KKMS.FourOreOnePayer.solveOrdinaryFourOreEquitable_exists",
    "KKMS.FourOreOnePayer.solveFourOre_full",
    "KKMS.FiveTwoPayer.solveThreeAccFive",
    "KKMS.FiveColorExact.solveTwoAccFive",
    "KKMS.FiveColorExact.repairNearFiveExact",
    "KKMS.FiveColorExact.solveResidualFiveExact_exists",
    "KKMS.FiveColorExact.solveOrdinaryFiveExactEquitable_exists",
    "KKMS.FiveColorExact.solveFiveExact_full",
    "KKMS.Section8Theorem.reachesBase_of_smallOrStrict",
    "KKMS.Section8Theorem.ordinarySolver_spec",
    "KKMS.Section8Theorem.solveSection8Op_cost_bounds",
    "KKMS.Section8Theorem.solveSection8Op_spec",
    "KKMS.Section8Theorem.solveSection8_spec",
    "KKMS.Section8Theorem.solveSection8_spec_textbook",
    "KKMS.Section8Theorem.pathGraph_section8_r4_r5",
    "KKMS.FixedOneInacc.solveOneInacc_spec",
    "KKMS.FixedChains.soloExchange_spec",
    "KKMS.FixedChainLoop.cleanAllBicliques_spec",
    "KKMS.FixedBoundary.solveBoundary_fn_spec",
    "KKMS.FixedHelpers.initHelperEnv_fn_spec",
    "KKMS.FixedLocalEngine.runLocalEngine_fn_spec",
    "KKMS.FixedReplayCore.testBipartiteReplay_fn_spec",
    "KKMS.FixedReplayTwo.solveReplayTwo_fn_spec",
    "KKMS.FixedReplayReq.runRequest_fn_spec",
    "KKMS.FixedReplayPin.pinSurviving_deg2_fn_spec",
    "KKMS.FixedDescent.solveDescent_fn_spec",
    "KKMS.FixedBalance.attachOddBicliques_spec",
    "KKMS.FixedTheorem.solvePhaseFixed_fn_spec",
    "KKMS.FixedTheorem.solveNearFixed_fn_spec",
    "KKMS.FixedTheorem.solveDivisibleStep_fn_spec",
    "KKMS.FixedTheorem.solveOrdinaryFixed_fn_spec",
    "KKMS.FixedTheorem.solveFixedByComponents_fn_spec",
    "KKMS.FixedMain.solveFixedFullOp_spec",
    "KKMS.FixedMain.solveFixedFull_spec",
)
COMPUTABLE_SOLVERS = (
    "KKMS.StrictOp.strictOreOp",
    "KKMS.DigraphOp.cliqueFactorOp",
    "KKMS.DigraphOp.digraphOp",
    "KKMS.LinearOp.decisionOp",
    "KKMS.CompensationLinear.compensationOp",
    "KKMS.LinearPairAndHole.moveHoleAny",
    "KKMS.LinearPairAndHole.moveHoleAnyOp",
    "KKMS.LinearPairAndHole.linearPairOp",
    "KKMS.LinearPairAndHole.threeShiftOp",
    "KKMS.Section10.solveLoadOp",
    "KKMS.Section10.solveTailSmallOp",
    "KKMS.Section10.solveTailSparseOp",
    "KKMS.Section8Theorem.ordinarySolver",
    "KKMS.Section8Theorem.solveSection8Op",
    "KKMS.Section8Theorem.solveSection8",
    "KKMS.FixedTheorem.divOracleFixed",
    "KKMS.FixedTheorem.solveOrdinaryFixed_fn",
    "KKMS.FixedTheorem.solveFixedByComponents_fn",
    "KKMS.FixedMain.solveFixedFullOp",
    "KKMS.FixedMain.solveFixedFull",
)
COMPUTABLE_MODULES = (
    "KKMS.StrictOp", "KKMS.DigraphOp", "KKMS.LinearOp", "KKMS.CompensationLinear",
    "KKMS.LinearPairAndHole", "KKMS.Section10", "KKMS.Section8Theorem",
    "KKMS.FixedMain", "KKMS.FixedTheorem", "KKMS.FixedDescent", "KKMS.FixedBoundary",
    "KKMS.FixedHelpers", "KKMS.FixedLocalEngine", "KKMS.FixedLocalTest",
    "KKMS.FixedReplayCore", "KKMS.FixedReplayPin", "KKMS.FixedReplayReq",
    "KKMS.FixedReplayTwo", "KKMS.FourOreClean", "KKMS.FourOreCleanTwo",
    "KKMS.FourOreTwoPayer", "KKMS.FourOreOnePayer", "KKMS.FiveTwoPayer",
    "KKMS.FiveColorExact",
)
AXIOM_CHECK_TARGETS = EXPORT_TARGETS
# All gates, including the historical names, must quote the proposition.
ORIGINAL_HEADLINES = frozenset({
    "theorem1_1_strictOre", "theorem1_1_existence", "corollary1_4_cliqueFactor",
    "corollary1_5_digraphOHS1", "proposition1_6_sharpness", "proposition7_10_limitExample",
    "theorem9_1_imbalance", "theorem1_3_construction", "theorem1_2_decision_of_kkOre",
})

FORBIDDEN_PATTERN = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|protected)\s+)?axioms\b"
    r"|\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|implemented_by|extern|partial|opaque)\b"
    r"|\bset_option\s+linter\s*\."
)
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


def lean_code(src: str, name: str) -> str:
    """Elide nested comments and strings, retaining positions and newlines."""
    buf = list(src)
    closing = dict(zip("([{⟨", ")]}⟩"))
    stack = []
    i = depth = 0
    while i < len(src):
        c = src[i]
        if src.startswith("/-", i):
            depth += 1
            buf[i:i+2] = "  "
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            buf[i:i+2] = "  "
            i += 2
        elif depth:
            if c != "\n":
                buf[i] = " "
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
            buf[i:j] = " " * (j-i)
            i = j
        elif c == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            require(j < len(src), f"{name}: unterminated string")
            buf[i:j+1] = ["\n" if ch == "\n" else " " for ch in src[i:j+1]]
            i = j+1
        else:
            if c in closing:
                stack.append((closing[c], i))
            elif c in closing.values():
                if not stack or stack.pop()[0] != c:
                    raise RuntimeError(f"{name}:{src.count(chr(10), 0, i)+1}: unexpected {c}")
            i += 1
    require(not depth, f"{name}: unterminated block comment")
    require(not stack, f"{name}: unclosed delimiters {stack[-3:]}")
    return "".join(buf)


KKOre_SHA256 = "1ab4d7ae608eed5d07226bd3b4f4be43ccd630319095e8cc59f860695f44c4a1"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
SOURCE_IMPORT = re.compile(r"^(?:public\s+)?import\s+([\w.]+)", re.M)
DECL = re.compile(r"^(?:theorem|lemma)\s+([\w]+(?:\.\w+)*)(?:\.\{[^}]*\})?", re.M)
NAMESPACE_LINE = re.compile(r"^(namespace|end)\s+([\w.]+)")


def qualified_declarations(source: str):
    """Read explicit namespaces on the project's top-level public proofs.

    Named sections have no effect on the namespace. The kernel export check
    below remains authoritative for declarations generated by elaboration.
    """
    stack = []
    for line in source.splitlines():
        scope = NAMESPACE_LINE.match(line)
        if scope:
            if scope[1] == "namespace":
                stack.append(scope[2])
            elif stack and scope[2] == stack[-1]:
                stack.pop()
        decl = DECL.match(line)
        if decl:
            yield ".".join([*stack, decl[1]])


def check_exports(sources: dict[str, str]) -> None:
    main = sources[MAIN_MODULE]
    spec = sources["KKMS.SpecGate"] + "\n" + sources["KKMS.SpecGateV4"] + "\n" + sources["KKMS.ChainGate"]
    decls = list(DECL.finditer(main))
    chunks = {m[1]: main[m.start():(decls[i+1].start() if i+1 < len(decls) else len(main))]
              for i, m in enumerate(decls)}
    require(len(chunks) == len(decls), "Duplicate main declaration")
    require(len(set(EXPORT_TARGETS)) == len(EXPORT_TARGETS), "Duplicate export")
    expected = {x.split(".")[-1] for x in EXPORT_TARGETS if x.startswith(MAIN_MODULE + ".")}
    require(expected == set(chunks), f"Main registration mismatch: {expected ^ chunks.keys()}")
    require(ORIGINAL_HEADLINES <= chunks.keys(), "Missing original theorem")
    bundle = chunks["verified_bundle"]
    require(re.match(r"theorem\s+verified_bundle\.\{u\}\s*:\s*KKMS\.SpecGate\.", bundle),
            "Unexpected bundle parameters")
    bundle_types = []
    bundle_proofs = []
    require("hKKOre" not in bundle and "_of_kkOre" not in bundle, "Open decision premise in bundle")
    for name, decl in chunks.items():
        if name.endswith("_rfl"):
            require(re.search(r":=\s*rfl\s*$", decl), f"Non-reflexive gate: {name}")
        elif name != "verified_bundle":
            require(name + "_rfl" in chunks, f"Missing rfl gate: {name}")
            m = re.match(r"theorem\s+\w+(?:\.\{u\})?\s*:\s*KKMS\.SpecGate\.(\w+)(?:\.\{u\})?\s*:=", decl)
            require(m is not None, f"Unexpected premise or signature on {name}")
            statement = m[1]
            universe = ".{u}" if ".{u}" in m[0] else ""
            require(re.search(rf"^def {statement}(?:\.\{{u\}})?\s*:\s*Prop\s*:=", spec, re.M),
                    f"Missing statement: {statement}")
            if name != "theorem1_2_decision_of_kkOre":
                bundle_types.append("KKMS.SpecGate." + statement + universe)
                bundle_proofs.append(name + universe)
                require(re.search(rf"\b{name}\b", bundle) and f"KKMS.SpecGate.{statement}" in bundle,
                        f"Missing bundle entry: {name}")
            gate = chunks[name + "_rfl"]
            require(f"KKMS.SpecGate.{statement}" in gate, f"Unrelated gate: {name}")
            u = re.escape(universe)
            require(re.match(rf"theorem\s+{name}_rfl{u}\s*:\s*KKMS\.SpecGate\.{statement}{u}\s*=", gate),
                    f"Expected proposition readback: {name}")
            body = spec.split(f"def {statement}{universe} : Prop :=", 1)[1].strip().split("\n\n", 1)[0].strip()
            if re.fullmatch(r"\w+Stmt", body):
                body = spec.split(f"def {body} : Prop :=", 1)[1].strip().split("\n\n", 1)[0].strip()
            rhs = gate.split("=", 1)[1].rsplit(":=", 1)[0].strip()
            require(" ".join(rhs.split()) == "(" + " ".join(body.split()) + ")",
                    f"Readback mismatch: {name}")
    expected_bundle = ("theorem verified_bundle.{u} : " + " ∧ ".join(bundle_types)
                       + " := ⟨" + ", ".join(bundle_proofs) + "⟩ end KKMS.MainTheorem")
    require(" ".join(bundle.split()) == expected_bundle, "Bundle type or proof differs from the closed gates")
    require("KKMS.OreBridge" in SOURCE_IMPORT.findall(sources["KKMS.EqualityDecision"])
            and "KKMS.admissible_equitable" in sources["KKMS.EqualityDecision"]
            and "hKKOre" not in sources["KKMS.EqualityDecision"],
            "Decision proof must use the proved bridge directly")
    require("KKOre.Main" in SOURCE_IMPORT.findall(sources["KKMS.OreBridge"])
            and "KKOre.kierstead_kostochka_ore" in sources["KKMS.OreBridge"],
            "Missing local KKOre bridge")
    pure_specs = {"KKMS.Spec", "KKMS.ResourceSpec", "KKMS.OpSemantics", "KKMS.SpecGate", "KKMS.SpecGateV4"}
    require(all(i.startswith("Mathlib.") or i in pure_specs
                for m in pure_specs
                for i in SOURCE_IMPORT.findall(sources[m])), "Proof import in specification")
    # Anti-cheat audits (Option B computable & v4.0.0 operational fidelity):
    for mod in ("KKMS.FixedSchedule", "KKMS.OpSemantics"):
        require(re.search(r"\|\s*idle\b", sources[mod]) is None, f"Forbidden dummy `| idle` constructor in {mod}")
    for mod in ("KKMS.SpecGate", "KKMS.SpecGateV4", "KKMS.ChainGate", "KKMS.MainTheorem"):
        require("∨ r = 4 ∨ r = 5" not in sources[mod], f"Forbidden r=4,5 exemption in {mod}")
    for mod in COMPUTABLE_MODULES:
        require(re.search(r"\bnoncomputable\b", sources[mod]) is None,
                f"Forbidden `noncomputable` in computable solver module {mod}")
    visited, visiting = set(), set()

    def visit(module):
        if module in visited:
            return
        require(module not in visiting, f"Import cycle: {module}")
        require(module in sources, f"Unknown project module: {module}")
        visiting.add(module)
        for dep in SOURCE_IMPORT.findall(sources[module]):
            if dep.split(".")[0] in ("KKMS", "KKOre"):
                visit(dep)
        visiting.remove(module)
        visited.add(module)

    visit("KKMS")
    require(MAIN_MODULE in visited and "KKOre.Main" in visited, "Unreachable main proof")
    available = {name for module in visited for name in qualified_declarations(sources[module])}
    for name in EXPORT_TARGETS:
        require(name in available, f"Missing declaration: {name}")
    visit("KKOre")
    require(set(sources) == visited, f"Unreachable files: {sources.keys() - visited}")


def scan_sources(root: Path) -> tuple[int, int]:
    sources = {}
    total_lines = 0
    hits = []
    for lib in ("KKMS", "KKOre"):
        for path in [root / (lib + ".lean"), *sorted((root/lib).rglob("*.lean"))]:
            rel = path.relative_to(root)
            source = path.read_text(encoding="utf-8")
            total_lines += len(source.splitlines())
            code = lean_code(source, str(rel))
            sources[".".join(rel.with_suffix("").parts)] = code
            for match in FORBIDDEN_PATTERN.finditer(code):
                line = code.count("\n", 0, match.start()) + 1
                hits.append(f"{rel}:{line}: {match.group()}")
    if hits:
        raise RuntimeError(f"Forbidden Lean constructs ({len(hits)} hits):\n" + "\n".join(hits[:20]))
    inherited = [root / "KKOre.lean", *sorted((root / "KKOre").rglob("*.lean"))]
    frozen = hashlib.sha256()
    for path in inherited:
        name = path.relative_to(root).as_posix().encode()
        frozen.update(name + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    require(len(inherited) == 42 and frozen.hexdigest() == KKOre_SHA256,
            "Inherited KKOre sources differ from the Pass 1 tree")
    lakefile = (root/"lakefile.toml").read_text()
    require((root/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0", "Lean pin mismatch")
    require(set(re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"', lakefile)) >= {"KKMS", "KKOre"},
            "Missing lean_lib")
    manifest = json.loads((root/"lake-manifest.json").read_text())
    require(f'rev = "{PIN}"' in lakefile and
            [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [PIN],
            "Mathlib pin mismatch")
    check_exports(sources)
    return len(sources), total_lines


def source_digest(root: Path) -> str:
    """Bind both kinds of audit report to the root modules, libraries and pins."""
    files = ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "KKMS.lean", "KKOre.lean"]
    files += sorted(p.relative_to(root).as_posix()
                    for name in ("KKMS", "KKOre") for p in (root/name).rglob("*.lean"))
    h = hashlib.sha256()
    for path in files:
        h.update(path.encode() + bytes(1))
        h.update(hashlib.sha256((root/path).read_bytes()).digest())
    return h.hexdigest()


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_computability_and_eval(root: Path, env: dict[str, str], lake_bin: Path) -> str:
    """Verify via Lean's own environment API that every executable solver is genuinely computable
    (`Lean.isNoncomputable env decl == false`) and run concrete `#eval` smoke tests."""
    checks = "\n".join(
        f'  let ok := !(Lean.isNoncomputable env `{name})\n'
        f'  if !ok then throwError "NONCOMPUTABLE_SOLVER: {name}"'
        for name in COMPUTABLE_SOLVERS
    )
    snippet = (
        "import KKMS\n"
        "import Lean\n"
        "open Lean in\n"
        "run_meta do\n"
        "  let env ← getEnv\n"
        f"{checks}\n"
        '  IO.println "COMPUTABILITY_OK"\n'
        "def evalDirPath6 : KKMS.LooplessDigraph (Fin 6) where\n"
        "  adj u v := u.val + 1 = v.val\n"
        "  loopless _ h := by omega\n"
        "instance : DecidableRel evalDirPath6.adj := fun u v => inferInstanceAs (Decidable (u.val + 1 = v.val))\n"
        "def evalMod3 : Fin 6 → Fin 3 := fun v => ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩\n"
        "#eval let r := KKMS.StrictOp.strictOreOp 6 3 (by omega) (by omega) (KKMS.Section8Theorem.pathGraph 6); (\"1_strictOreOp\", r.memValid, r.output.isSome, r.steps)\n"
        "#eval let r := KKMS.DigraphOp.cliqueFactorOp 3 2 (by omega) (by omega) (KKMS.Section8Theorem.pathGraph 6)ᶜ; (\"2_cliqueFactorOp\", r.memValid, r.output.isSome, r.steps)\n"
        "#eval let r := KKMS.DigraphOp.digraphOp 6 3 (by omega) (by omega) evalDirPath6; (\"3_digraphOp\", r.1.memValid, r.1.output.isSome, r.2.1)\n"
        "#eval let r := KKMS.LinearOp.decisionOp 6 3 (KKMS.Section8Theorem.pathGraph 6); (\"4_decisionOp\", r.memValid, r.output)\n"
        "#eval let r := KKMS.CompensationLinear.compensationOp (KKMS.Section8Theorem.pathGraph 6) evalMod3; (\"5_compensationOp\", r.memValid, r.output.isSome)\n"
        "#eval let r := KKMS.LinearPairAndHole.moveHoleAny (KKMS.Section8Theorem.pathGraph 6) Finset.univ 3 0 evalMod3; (\"6_moveHoleAny\", r.2.val)\n"
        "#eval let r := KKMS.LinearPairAndHole.moveHoleAnyOp (KKMS.Section8Theorem.pathGraph 6) Finset.univ 0 evalMod3; (\"7_moveHoleAnyOp\", r.1.memValid, r.1.output.isSome, r.2.val)\n"
        "#eval let r := KKMS.LinearPairAndHole.linearPairOp (n := 5) (r := 3) (by omega) (KKMS.Section8Theorem.pathGraph 5); (\"8_linearPairOp\", r.memValid, r.output.isSome)\n"
        "#eval let r := KKMS.LinearPairAndHole.threeShiftOp KKMS.LinearPairAndHole.tripleSharpGraph 0 KKMS.LinearPairAndHole.tripleSharpColor; (\"9_threeShiftOp\", r.1.memValid, r.1.output.isSome, r.2)\n"
        "#eval let r := KKMS.Section10.solveLoadOp (h := 5) (r := 3) (by omega) (by omega) (KKMS.Section8Theorem.pathGraph 5); (\"10_solveLoadOp\", r.memValid, r.output.isSome)\n"
        "#eval let r := KKMS.Section10.solveTailSmallOp (n := 7) (r := 3) (by omega) (by omega) (KKMS.Section8Theorem.pathGraph 7); (\"11_solveTailSmallOp\", r.memValid, r.output.isSome)\n"
        "#eval let r := KKMS.Section10.solveTailSparseOp (n := 8) (r := 3) (by omega) (by omega) (KKMS.Section8Theorem.pathGraph 8); (\"12_solveTailSparseOp\", r.memValid, r.output.isSome)\n"
        "#eval let c := KKMS.Section8Theorem.ordinarySolver (KKMS.Section8Theorem.pathGraph 6) 3 (by omega) Finset.univ; (\"13_ordinarySolver\", (c 0).val)\n"
        "#eval let r4 := (KKMS.Section8Theorem.solveSection8Op 10 4 (by omega) (KKMS.Section8Theorem.pathGraph 10)).1; let r5 := (KKMS.Section8Theorem.solveSection8Op 10 5 (by omega) (KKMS.Section8Theorem.pathGraph 10)).1; (\"14_solveSection8Op\", r4.memValid, r4.steps, r5.memValid, r5.steps)\n"
        "#eval let r := KKMS.Section8Theorem.solveSection8 6 3 (by omega) (KKMS.Section8Theorem.pathGraph 6); (\"15_solveSection8\", r.1.isSome, r.2.2.1)\n"
        "#eval let r := (KKMS.FixedTheorem.divOracleFixed 6 3 (by omega)).solve (KKMS.Section8Theorem.pathGraph 6) Finset.univ 2; (\"16_divOracleFixed\", (r.1 0).val, r.2.totalTime)\n"
        "#eval let r := KKMS.FixedTheorem.solveOrdinaryFixed_fn (KKMS.Section8Theorem.pathGraph 6) Finset.univ 3 (by omega); (\"17_solveOrdinaryFixed_fn\", (r.1 0).val, r.2.totalTime)\n"
        "#eval let r := KKMS.FixedTheorem.solveFixedByComponents_fn (KKMS.Section8Theorem.pathGraph 6) Finset.univ 3 (by omega); (\"18_solveFixedByComponents_fn\", r.1.isSome, r.2.length)\n"
        "#eval let r := KKMS.FixedMain.solveFixedFullOp 6 3 (by omega) (KKMS.Section8Theorem.pathGraph 6); (\"19_solveFixedFullOp\", r.memValid, r.output.isSome, r.steps)\n"
        "#eval let r := KKMS.FixedMain.solveFixedFull 6 3 (by omega) (KKMS.Section8Theorem.pathGraph 6); (\"20_solveFixedFull\", r.1.isSome, r.2.1)\n"
    )
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input=snippet,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0 or "COMPUTABILITY_OK" not in proc.stdout:
        raise RuntimeError(f"Computability / #eval check failed:\n{proc.stdout}")
    return proc.stdout.strip()


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> tuple[dict[str, list[str]], str]:
    snippet_lines = ["import KKMS"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for line in proc.stdout.splitlines():
        m = AXIOM_LINE_RE.match(line.strip())
        if m:
            name, raw_ax = m.group(1), m.group(2).strip()
            reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
            continue
        m0 = NO_AXIOM_LINE_RE.match(line.strip())
        if m0:
            reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported, proc.stdout


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check source, pins, imports and exports without looking up or invoking any binaries")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--allow-missing-nanoda", action="store_true")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--report-out", type=Path)
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()

    log_lines: list[str] = []

    def emit(msg: str) -> None:
        print(msg)
        log_lines.append(msg)

    digest = source_digest(root)
    file_count, total_lines = scan_sources(root)
    emit(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs")

    emit(f"Source SHA-256: {digest}")
    if args.static_only:
        emit(f"STATIC ONLY: {len(EXPORT_TARGETS)} registered targets. No elaboration or kernel replay.")
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(dict(mode="static-only", source_sha256=digest, file_count=file_count,
                total_lines=total_lines, targets=EXPORT_TARGETS), indent=2) + "\n")
        if args.report_out:
            args.report_out.parent.mkdir(parents=True, exist_ok=True)
            args.report_out.write_text("\n".join(log_lines) + "\n")
        return 0
    if sys.platform == "darwin":
        raise RuntimeError("Run the build and proof replay on the remote node. Use --static-only here.")
    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker", "leanchecker-paranoid"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    if args.skip_build:
        emit("[2/6] Build skipped (--skip-build)")
    else:
        run_checked([str(bins["lake"]), "--wfail", "build", "KKMS"], root, env, "lake --wfail build")
        emit("[2/6] `lake --wfail build KKMS` exited 0 (0 warnings)")

    axioms_map, raw_axioms = check_print_axioms(root, env, bins["lake"])
    emit("[3/6] `#print axioms` OK:")
    for name in AXIOM_CHECK_TARGETS:
        emit(f"      - {name}: {axioms_map[name]}")
    comp_out = check_computability_and_eval(root, env, bins["lake"])
    emit(f"      Computability (`Lean.isNoncomputable == false` on {len(COMPUTABLE_SOLVERS)} solvers) + `#eval` OK:")
    for line in comp_out.splitlines():
        emit(f"        {line}")

    report: dict[str, object] = {
        "file_count": file_count,
        "source_sha256": digest,
        "targets": EXPORT_TARGETS,
        "computable_solvers": COMPUTABLE_SOLVERS,
        "computability_and_eval": comp_out,
        "build_ran": not args.skip_build,
        "total_lines": total_lines,
        "axioms": axioms_map,
        "raw_print_axioms": raw_axioms.strip(),
    }

    with tempfile.TemporaryDirectory(prefix="kkms-lean-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "kkms.ndjson"
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        report["export"] = summary
        emit(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['total_exported_decls']} declarations, "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}"
        )

        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        lc_line = lc_out.strip().splitlines()[-1] if lc_out.strip() else "exit 0"
        emit(f"[5/6] `leanchecker --from-export`: {lc_line}")
        report["leanchecker_from_export"] = lc_line

        if "leanchecker-paranoid" in bins:
            lcp_out = run_checked(
                [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
                root,
                env,
                "leanchecker-paranoid --from-export",
            )
            lcp_line = lcp_out.strip().splitlines()[-1] if lcp_out.strip() else "exit 0"
            emit(f"      `leanchecker-paranoid --from-export`: {lcp_line}")
            report["leanchecker_paranoid_from_export"] = lcp_line

        if args.fresh:
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            emit(f"      `lake env leanchecker --fresh {MAIN_MODULE}`: exit 0")
            report["leanchecker_fresh"] = "exit 0"

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            last_line = nanoda_out.strip().splitlines()[-1] if nanoda_out.strip() else "exit 0"
            emit(f"[6/6] `nanoda_bin`: {last_line}")
            report["nanoda_bin"] = last_line
            report["nanoda_stdout"] = nanoda_out.strip()
        elif args.allow_missing_nanoda:
            emit("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda and binary not found)")
        else:
            raise FileNotFoundError("`nanoda_bin` not found in `lake env`")

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            emit(f"      Wrote archive {args.archive} (sha256={gz_sha})")
            report["archive_sha256"] = gz_sha

    elapsed = time.monotonic() - t0
    report["elapsed_seconds"] = round(elapsed, 2)
    require(digest == source_digest(root), "Project inputs changed during the audit")
    full = not args.skip_build and "nanoda_bin" in report and "leanchecker_paranoid_from_export" in report
    report["mode"] = "full-replay" if full else "partial-replay"
    emit(f"ALL CHECKS PASSED in {elapsed:.1f}s" if full else
         f"PARTIAL REPLAY finished in {elapsed:.1f}s. At least one verification step was skipped.")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.report_out:
        args.report_out.parent.mkdir(parents=True, exist_ok=True)
        full_text = "\n".join(log_lines) + "\n\n--- RAW #print axioms ---\n" + raw_axioms.strip() + "\n"
        args.report_out.write_text(full_text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
