module

public import Ext12.Counterexample

/-! Verifying the actual radical filtration. The two higher projections
are lifted with errors in later layers, so the perturbation of the
quadratic multiplication is retained throughout. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open Module LinearMap Function IsLocalRing Balance
open scoped TensorProduct

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

def getOne : ↥(Mid k U Y) →ₗ[k] Dual k (C k U Y) :=
  (LinearMap.proj (1:I)).comp (Mid k U Y).subtype

theorem getOne_onto : Surjective (getOne (k:=k) (U:=U) (Y:=Y)) := by
  intro b
  obtain ⟨c,hc⟩ := LinearMap.dualMap_surjective_of_injective
    (coord_faithful (k:=k) (U:=U) (Y:=Y)) (-(b.comp (ctest k U Y 1)))
  refine ⟨⟨![c,b,0],?_⟩,rfl⟩
  intro q
  have he : c (ctest k U Y 0 q) = - b (ctest k U Y 1 q) :=
    LinearMap.congr_fun hc q
  simp [I,Fin.sum_univ_succ,he]

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

theorem liftP (h : Surjective D.m₂) (p : Pts k J S) :
    ∃ b, (D.tbl A).axis 0 p b 0 ∈ maximalIdeal (D.tbl A).R ^ 2 := by
  obtain ⟨t,ht⟩ := h (fun _ _ => p)
  suffices ∃ b, (D.tbl A).axis 0 (D.m₂ t false false) b 0 ∈
      maximalIdeal (D.tbl A).R ^ 2 by rwa [ht] at this
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    let q := col k Y (slot false) u
    let r := col k Y (slot false) v
    have hh : (D.tbl A).mu q r = D.m₂ (u ⊗ₜ[k] v) false false := by
      funext j
      change (Perazzo.block k S).mu (D.inc q j) (D.inc r j) = _
      rw [inc_slot,inc_slot]
      rfl
    refine ⟨(D.tbl A).delta q r,?_⟩
    have hx := Ideal.mul_mem_mul ((D.tbl A).axis_mem_max q 0 0 0)
      ((D.tbl A).axis_mem_max r 0 0 0)
    simpa [Table.axis_mul,hh,pow_two] using hx
  | add x y hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨b+c,by simpa [Table.axis_add] using (maximalIdeal (D.tbl A).R ^ 2).add_mem hb hc⟩

def canLift : Submodule k (Dual k (C k U Y)) where
  carrier := {b | ∃ s, (D.tbl A).axis 0 0 b s ∈ maximalIdeal (D.tbl A).R ^ 3}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro b c ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,by simpa [Table.axis_add] using (maximalIdeal (D.tbl A).R ^ 3).add_mem hs ht⟩
  smul_mem' := by
    rintro a b ⟨s,hs⟩
    refine ⟨a • s,?_⟩
    have he : (D.tbl A).axis 0 0 (a • b) (a • s) = a • (D.tbl A).axis 0 0 b s := by
      apply (D.tbl A).asLayers.injective
      simp [Table.axis_apply,Prod.smul_mk]
    rw [he]
    exact ((maximalIdeal (D.tbl A).R ^ 3 : Ideal _).restrictScalars k).smul_mem a hs

theorem liftB (h : Surjective D.m₂) (h₃ : total k (D.op₃ A))
    (b : Dual k (C k U Y)) :
    ∃ s, (D.tbl A).axis 0 0 b s ∈ maximalIdeal (D.tbl A).R ^ 3 := by
  change b ∈ D.canLift A
  by_contra hb
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have he : f.comp getOne = 0 := by
    apply h₃
    intro p u
    rw [← Submodule.mem_bot k,← hz]
    refine ⟨getOne (D.op₃ A p u),?_,rfl⟩
    change (D.op₃ A p u).val 1 ∈ D.canLift A
    rw [D.op₃_value]
    obtain ⟨c,hc⟩ := D.liftP A h p
    let q := col k Y 1 u
    have hx := Ideal.mul_mem_mul hc ((D.tbl A).axis_mem_max q 0 0 0)
    change (D.tbl A).qp q p ∈ D.canLift A
    refine ⟨(D.tbl A).qb q c,?_⟩
    rw [pow_succ]
    simpa [Table.axis_mul] using hx
  obtain ⟨x,rfl⟩ := getOne_onto b
  exact hf (LinearMap.congr_fun he x)

theorem liftS (hu : 1 < finrank k U) (h : Surjective D.m₂)
    (h₃ : total k (D.op₃ A)) (s : Dual k (W k)) :
    (D.tbl A).axis 0 0 0 s ∈ maximalIdeal (D.tbl A).R ^ 4 := by
  obtain ⟨f,u,_,hf⟩ := pick_dual hu (0:U)
  let t : I → Dual k (W k) := ![(-s (unit k 1)) • (LinearMap.proj 0 : Dual k (W k)),s,0]
  have ht : ∑ i, t i (unit k i) = 0 := by
    simp [t,I,Fin.sum_univ_succ,show unit k 0 0 = 1 by simp [unit]]
  obtain ⟨z,hz⟩ := D.liftB A h h₃ (byTrace Y t f ht)
  let q := col k Y 1 u
  have he := D.top_action A t f ht u 1 0 0 0
  rw [hf,one_smul] at he
  have hx := Ideal.mul_mem_mul hz ((D.tbl A).axis_mem_max q 0 0 0)
  rw [pow_succ]
  change (D.tbl A).axis 0 0 0 (t 1) ∈ _
  rw [← he]
  simpa [Table.axis_mul,q] using hx

theorem tailB (hu : 1 < finrank k U) (h : Surjective D.m₂)
    (h₃ : total k (D.op₃ A)) (b : Dual k (C k U Y)) (s : Dual k (W k)) :
    (D.tbl A).axis 0 0 b s ∈ maximalIdeal (D.tbl A).R ^ 3 := by
  obtain ⟨z,hz⟩ := D.liftB A h h₃ b
  have hx := D.liftS A hu h h₃ (s-z)
  have hw := Ideal.pow_le_pow_right (I:=maximalIdeal (D.tbl A).R) (show 3 ≤ 4 by decide) hx
  simpa [Table.axis_add] using (maximalIdeal (D.tbl A).R ^ 3).add_mem hw hz

theorem tailP (hu : 1 < finrank k U) (h : Surjective D.m₂)
    (h₃ : total k (D.op₃ A)) (p : Pts k J S) (b : Dual k (C k U Y)) (s : Dual k (W k)) :
    (D.tbl A).axis 0 p b s ∈ maximalIdeal (D.tbl A).R ^ 2 := by
  obtain ⟨c,hc⟩ := D.liftP A h p
  have hx := D.tailB A hu h h₃ (b-c) s
  have hw := Ideal.pow_le_pow_right (I:=maximalIdeal (D.tbl A).R) (show 2 ≤ 3 by decide) hx
  simpa [Table.axis_add] using (maximalIdeal (D.tbl A).R ^ 2).add_mem hw hc

end Params
end Ext12.Columns
