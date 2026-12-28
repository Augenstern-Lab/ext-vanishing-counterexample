module
public import Ext12.Trace

/-! The sign dimensions of the trace quotient. No external rank computation. -/

@[expose] public section
noncomputable section
open LinearMap Module Function
namespace Ext12.Trace

variable {k : Type*} [Field k]

def quotientFlip (k : Type*) [Field k] :
    range (project k) →ₗ[k] range (project k) :=
  (flip k).restrict (by
    rintro _ ⟨F,rfl⟩
    exact ⟨_,project_flip F⟩)

theorem quotientFlip_sq : Involutive (quotientFlip k) := fun _ => rfl

def band (k : Type*) [Field k] (d : I) : Raw k →ₗ[k] (I → Vec k) where
  toFun F i := F i (i + d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem three_edges (i j : I) : i = j ∨ j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem plus_bound : finrank k (Correction.plus (flip k)) ≤ 18 := by
  let f := ((band k 0).prod (band k 1)).domRestrict (Correction.plus (flip k))
  have hf : Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    have h0 (i : I) : (x : Raw k) i i = 0 := by
      simpa [f,band] using congrFun (congrArg Prod.fst hx) i
    have h1 (i : I) : (x : Raw k) i (i+1) = 0 := congrFun (congrArg Prod.snd hx) i
    apply Subtype.ext
    funext i j
    rcases three_edges i j with rfl|rfl|rfl
    · exact h0 _
    · exact h1 _
    · have h := congrFun (congrFun (Correction.onPlus (flip k) x) (j+1)) j
      exact h.symm.trans (h1 j)
  simpa [Vec,I,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hf

variable [CharZero k]

theorem minus_bound : finrank k (Correction.minus (flip k)) ≤ 9 := by
  let f := (band k 1).domRestrict (Correction.minus (flip k))
  have hf : Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    have h1 (i : I) : (x : Raw k) i (i+1) = 0 := congrFun hx i
    have skew (i j : I) : (x : Raw k) i j = -(x : Raw k) j i :=
      congrFun (congrFun (Correction.onMinus (flip k) x) j) i
    apply Subtype.ext
    funext i j
    change (x : Raw k) i j = 0
    rcases three_edges i j with rfl|rfl|rfl
    · have zero : (2 : k) • (x : Raw k) i i = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp (skew i i)
      exact (smul_eq_zero.mp zero).resolve_left two_ne_zero
    · exact h1 _
    · rw [skew, h1, neg_zero]
  simpa [Vec,I,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hf

def addTrace (S : Submodule k (range (project k))) (f : Vec k →ₗ[k] Vec k) :
    (S × Vec k) →ₗ[k] Raw k :=
  ((range (project k)).subtype.comp S.subtype).coprod
    ((insertTr k).comp (LinearMap.id.prod f))

omit [CharZero k] in
theorem addTrace_apply (S : Submodule k (range (project k))) (f : Vec k →ₗ[k] Vec k)
    (z : S × Vec k) :
    addTrace S f z = (z.1.val.val : Raw k) + insertTr k (z.2, f z.2) := rfl

theorem addTrace_injective (S : Submodule k (range (project k))) (f : Vec k →ₗ[k] Vec k) :
    Injective (addTrace S f) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  rw [addTrace_apply] at hx
  have hfix : project k x.1.val.val = x.1.val.val := by
    obtain ⟨y,hy⟩ := x.1.val.property
    rw [← hy,project_twice]
  have h := congrArg (project k) hx
  rw [map_add, hfix, project_insert, add_zero, map_zero] at h
  rw [h,zero_add] at hx
  have hz := insert_injective (hx.trans (map_zero (insertTr k)).symm)
  exact Prod.ext (Subtype.ext (Subtype.ext h)) (congrArg Prod.fst hz)

theorem dimensions : finrank k (Correction.plus (quotientFlip k)) = 15 ∧
    finrank k (Correction.minus (quotientFlip k)) = 6 := by
  let A := Correction.plus (quotientFlip k)
  let B := Correction.minus (quotientFlip k)
  have hA : range (addTrace A LinearMap.id) ≤ Correction.plus (flip k) := by
    rintro _ ⟨z,rfl⟩
    change flip k (addTrace A LinearMap.id z) - addTrace A LinearMap.id z = 0
    have hf : flip k z.1.val.val = z.1.val.val :=
      congrArg Subtype.val (Correction.onPlus (quotientFlip k) z.1)
    rw [addTrace_apply, map_add, hf, flip_insert]
    exact sub_self _
  have hB : range (addTrace B (-LinearMap.id)) ≤ Correction.minus (flip k) := by
    rintro _ ⟨z,rfl⟩
    change flip k (addTrace B (-LinearMap.id) z) + addTrace B (-LinearMap.id) z = 0
    have hf : flip k z.1.val.val = -z.1.val.val :=
      congrArg Subtype.val (Correction.onMinus (quotientFlip k) z.1)
    have neg : (z.2, (-LinearMap.id : Vec k →ₗ[k] Vec k) z.2).swap =
        -(z.2, (-LinearMap.id : Vec k →ₗ[k] Vec k) z.2) := by
      ext <;> simp
    rw [addTrace_apply, map_add, hf, flip_insert, neg, map_neg]
    abel
  have : Module.Free k A := Module.Free.of_divisionRing k A
  have : Module.Free k B := Module.Free.of_divisionRing k B
  have hp := (Submodule.finrank_mono hA).trans plus_bound
  have hm := (Submodule.finrank_mono hB).trans minus_bound
  rw [LinearMap.finrank_range_of_inj (addTrace_injective _ _), Module.finrank_prod,
    Module.finrank_pi, Fintype.card_fin] at hp hm
  have hs := (Correction.decompose (quotientFlip k) quotientFlip_sq two_ne_zero).finrank_eq
  rw [dim_project,Module.finrank_prod] at hs
  unfold A at hp
  unfold B at hm
  omega

end Ext12.Trace
