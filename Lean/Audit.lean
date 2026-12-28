import Ext12
import Lean.Util.CollectAxioms

/- Audit imported declarations by their defining modules, including private
names. This is a diagnostic command, never used to produce a proof. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut mods : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for modName in env.header.moduleNames, m in env.header.moduleData do
    if (`Ext12).isPrefixOf modName then
      mods := mods + 1
      let mut localThms : Nat := 0
      for n in m.constNames do
        total := total + 1
        if let some (.thmInfo _) := env.find? n then
          thms := thms + 1
          localThms := localThms + 1
        let axs ← Lean.collectAxioms n
        for ax in axs do
          unless allowed.contains ax do
            throwError "Unapproved dependency {ax} in {n} of {modName}"
      logInfo m!"MODULE {modName} declarations={m.constNames.size} theorems={localThms}"
  if mods < 2 ∨ thms = 0 then throwError "Empty audit"
  for n in [``Ext12.Explicit.main, ``Ext12.Explicit.refutation, ``Ext12.Explicit.counterexample,
      ``Ext12.Explicit.hilbert_function, ``Ext12.Explicit.fixed_first, ``Ext12.Explicit.fixed_second] do
    let some (.thmInfo t) := env.find? n | throwError "No theorem {n}"
    if t.type.isForall then throwError "Top-level parameters or hypotheses in {n}"
    logInfo m!"CLOSED {n}"
  logInfo m!"AUDIT_OK modules={mods} declarations={total} theorems={thms}"

#print axioms Ext12.Homology.vanishings_iff_rowProduct_bijective
#print axioms Ext12.Columns.Params.nonGorenstein
#print axioms Ext12.Incidence.quadratic_span_63
#print axioms Ext12.Columns.Params.intersection_dimension
#print axioms Ext12.Columns.Params.kerFlip_signs
#print axioms Ext12.Columns.Params.lift_correction
#print axioms Ext12.Columns.Params.actual_onto
#print axioms Ext12.Columns.Params.first_and_size
#print axioms Ext12.Columns.Params.conditional_example
#print Ext12.Columns.Params.Ranks
#check Ext12.Columns.Params.conditional_example
#print axioms Ext12.Explicit.model
#print axioms Ext12.Grid.Two.certificate
#print axioms Ext12.Grid.Three.certificate
#print axioms Ext12.Explicit.fixed_quartic_rank
#print axioms Ext12.Explicit.triple_rank
#print axioms Ext12.Explicit.pos_injective
#print axioms Ext12.Explicit.fixed_local
#print axioms Ext12.Explicit.fixed_separate
#print axioms Ext12.Explicit.fixed_coverage
#print axioms Ext12.Explicit.fixed_first_size
#print axioms Ext12.Explicit.fixed_sufficient
#print Ext12.Columns.Params.fills
#print Ext12.Columns.Params.Vanishes
#check Ext12.Explicit.choose_correction
#check Ext12.Explicit.fixed_sufficient

#print axioms Ext12.Digits.rank_transfer
#print axioms Ext12.Explicit.fixed_quadratic
#print axioms Ext12.Explicit.fixed_signs
#print axioms Ext12.Explicit.Five.five
#print axioms Ext12.Explicit.fixed_push3
#print axioms Ext12.Explicit.fixed_ranks
#print axioms Ext12.Explicit.lead_eval
#print axioms Ext12.Explicit.fixed_leading
#print axioms Ext12.Explicit.fixed_first
#print axioms Ext12.Explicit.fixed_lower
#print axioms Ext12.Explicit.fixed_second_iff
#print axioms Ext12.Explicit.fixed_second_eq
#print axioms Ext12.Explicit.exact_table
#print Ext12.Columns.Params.leading
#print Ext12.Explicit.A
#print Ext12.Explicit.D
#check Ext12.Explicit.fixed_iff
#check Ext12.Explicit.fixed_first
#check Ext12.Explicit.fixed_lower
#check Ext12.Explicit.fixed_second_eq
#check Ext12.Explicit.exact_table

#print axioms Ext12.Columns.Params.top_tensor
#print axioms Ext12.Balance.total_of_small
#print axioms Ext12.Columns.Params.capture_detect
#print axioms Ext12.Columns.Params.tensor_upper
#print axioms Ext12.Explicit.fixed_x
#print axioms Ext12.Explicit.Tests.fixed_tests
#print axioms Ext12.Explicit.Tests.fixed_third
#print axioms Ext12.Explicit.via_fourth
#print Ext12.Balance.eqSpace
#print Ext12.Columns.Params.op₃
#check Ext12.Explicit.Tests.fixed_third
#check Ext12.Explicit.via_fourth

#print axioms Ext12.Explicit.Grouped.special_bound
#print axioms Ext12.Explicit.Grouped.fixed_kernel
#print axioms Ext12.Columns.mid_dim
#print axioms Ext12.Explicit.Grouped.gen_bij
#print axioms Ext12.Explicit.Grouped.op_eval
#print axioms Ext12.Explicit.Grouped.cover_forms
#print axioms Ext12.Explicit.Grouped.fourth_done
#print axioms Ext12.Explicit.fixed_tensor_dimension
#print axioms Ext12.Explicit.fixed_second
#print axioms Ext12.Explicit.fixed_bijection
#print axioms Ext12.Explicit.counterexample
#print axioms Ext12.Explicit.not_two_ext_implication
#print Ext12.Homology.Canonical
#print Ext12.Homology.Canonical.equiv_smul
#print Ext12.Table.socle
#print Ext12.Explicit.powers
#check Ext12.Explicit.Grouped.fourth_done
#check Ext12.Explicit.fixed_tensor_dimension
#check Ext12.Explicit.fixed_bijection
#check Ext12.Explicit.fixed_second
#check Ext12.Explicit.counterexample
#check Ext12.Explicit.not_two_ext_implication

#print axioms Ext12.Homology.infinite_self
#print axioms Ext12.Explicit.socle_four
#print axioms Ext12.Explicit.hilbert_function
#print axioms Ext12.Explicit.infinite_dimension
#print axioms Ext12.Explicit.main
#print axioms Ext12.Explicit.refutation
#print Ext12.Table.power
#print Ext12.Table.hilbert
#check Ext12.Explicit.radical_sizes
#check Ext12.Explicit.hilbert_function
#check Ext12.Explicit.infinite_dimension
#check Ext12.Explicit.main
#check Ext12.Explicit.refutation
