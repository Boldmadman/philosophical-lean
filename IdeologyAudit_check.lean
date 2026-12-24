import IdeologyAudit
import IdeologyParse
import IdeologyCompare
import IdeologyFidelity
import IdeologyPipeline
import IdeologyPreserve

#print axioms kinds_length
#print axioms only_theorem_bears_proof
#print axioms rhetoric_not_proof
#print axioms excludes_swap
#print axioms no_joint_theory
#print axioms conflict_at_axiom_layer
#print axioms theoryA_consistent
#print axioms axioms_coexist_without_bridge
#print axioms unprovedBoundary_holds
#print axioms auditA_boundary
#print axioms auditB_boundary
-- IdeologyParse
#print axioms IdeologyParse.classify_def
#print axioms IdeologyParse.classify_rhet
#print axioms IdeologyParse.classify_val
#print axioms IdeologyParse.classify_emp
#print axioms IdeologyParse.classify_thm
#print axioms IdeologyParse.classify_none
#print axioms IdeologyParse.classify_mem_kinds
#print axioms IdeologyParse.classify_rhetoric_not_proof
#print axioms IdeologyParse.decompose_length
#print axioms IdeologyParse.decompose_text
#print axioms IdeologyParse.decompose_kinds
#print axioms IdeologyParse.parsed_proofBearing_iff
-- IdeologyCompare
#print axioms IdeologyCompare.audits_same_kind_structure
#print axioms IdeologyCompare.auditA_one_theorem_claim
#print axioms IdeologyCompare.auditB_one_theorem_claim
#print axioms IdeologyCompare.audits_one_proofBearing_claim
#print axioms IdeologyCompare.audits_one_valueAxiom_each
#print axioms IdeologyCompare.comparison_no_joint
#print axioms IdeologyCompare.comparison_conflict_symm
#print axioms IdeologyCompare.comparison_shared_bridge
#print axioms IdeologyCompare.comparisonAB_no_joint
#print axioms IdeologyCompare.only_A_consistent
#print axioms IdeologyCompare.only_B_consistent
#print axioms IdeologyCompare.neither_consistent
#print axioms IdeologyCompare.verdict_trichotomy
#print axioms IdeologyCompare.bridge_alone_decides_nothing
#print axioms IdeologyCompare.comparison_conclusion_is_theorem
#print axioms IdeologyCompare.comparison_rhetoric_not_proofBearing
-- IdeologyFidelity
#print axioms IdeologyFidelity.faithful_id
#print axioms IdeologyFidelity.faithful_comp
#print axioms IdeologyFidelity.faithful_equiv_iff
#print axioms IdeologyFidelity.faithful_preserves_entails
#print axioms IdeologyFidelity.faithful_reflects_entails
#print axioms IdeologyFidelity.faithful_entails_singleton_iff
#print axioms IdeologyFidelity.faithful_injective_up_to_equiv
#print axioms IdeologyFidelity.const_true_not_faithful
#print axioms IdeologyFidelity.same_target_different_fidelity
#print axioms IdeologyFidelity.fidelity_not_syntactic
#print axioms IdeologyFidelity.entails_preservation_requires_faithfulness
-- IdeologyPipeline
#print axioms IdeologyPipeline.mem_proofObligations_iff
#print axioms IdeologyPipeline.proofObligations_subset
#print axioms IdeologyPipeline.proofObligations_all_theorem
#print axioms IdeologyPipeline.proofObligations_length_le
#print axioms IdeologyPipeline.report_obligations_subset
#print axioms IdeologyPipeline.report_obligations_all_theorem
#print axioms IdeologyPipeline.report_parsed_length
#print axioms IdeologyPipeline.pipeline_summary
#print axioms IdeologyPipeline.chain_breaks_without_faithful
#print axioms IdeologyPipeline.ledger_has_proved_and_assumed
#print axioms IdeologyPipeline.ledger_counts
#print axioms IdeologyPipeline.assumed_stations_are_not_proved
-- IdeologyPreserve
#print axioms IdeologyPreserve.reach_map
#print axioms IdeologyPreserve.reach_of_map
#print axioms IdeologyPreserve.solvable_fwd
#print axioms IdeologyPreserve.solvable_bwd
#print axioms IdeologyPreserve.solvable_iff
#print axioms IdeologyPreserve.invariant_iff
#print axioms IdeologyPreserve.sim_not_enough
#print axioms IdeologyPreserve.star_map
#print axioms IdeologyPreserve.star_lift
#print axioms IdeologyPreserve.canReachGoal_map
#print axioms IdeologyPreserve.canReachGoal_lift
#print axioms IdeologyPreserve.cover_same_class_canReach
#print axioms IdeologyPreserve.separable_not_merged
