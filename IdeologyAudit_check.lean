import IdeologyAudit
import IdeologyParse
import IdeologyCompare
import IdeologyFidelity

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
