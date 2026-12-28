module
public import Ext12.Column

/-! Linear independence of the six tests on rows and columns in
layers three and four. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function

abbrev Mat (X : Type) := I → I → X

variable {k X V U Y : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]

def joint (a : I → X →ₗ[k] V) :
    ((I → X) × (I → X)) →ₗ[k] Mat V where
  toFun x i j := a j (x.1 i) + a i (x.2 j)
  map_add' x y := by funext i j; simp; abel
  map_smul' c x := by funext i j; simp [smul_add]

def apart (a : I → X →ₗ[k] V) : Prop :=
  ∀ i j : I, i ≠ j → ∀ x y, a i x + a j y = 0 → x = 0 ∧ y = 0

theorem joint_inj {a : I → X →ₗ[k] V} (h : apart a) : Injective (joint a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply Prod.ext
  · funext i
    obtain ⟨j,hj⟩ := exists_ne i
    exact (h j i hj _ _ (congrFun (congrFun hz i) j)).1
  · funext j
    obtain ⟨i,hi⟩ := exists_ne j
    exact (h j i hi.symm _ _ (congrFun (congrFun hz i) j)).2

def rowDual (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Mat (Dual k V) ≃ₗ[k] Dual k (Mat V) :=
  (LinearEquiv.piCongrRight fun _ : I =>
    (LinearMap.lsum k (fun _ : I => V) k (M := k))).trans
    (LinearMap.lsum k (fun _ : I => I → V) k (M := k))

theorem rowDual_apply (B : Mat (Dual k V)) (x : Mat V) :
    rowDual k V B x = ∑ i, ∑ j, B i j (x i j) := by
  simp [rowDual,lsum_apply,LinearMap.sum_apply]

def constrain (a : I → X →ₗ[k] V) :
    Mat (Dual k V) →ₗ[k] Dual k ((I → X) × (I → X)) :=
  (joint a).dualMap.comp (rowDual k V).toLinearMap

theorem constrain_onto {a : I → X →ₗ[k] V} (h : apart a) : Surjective (constrain a) :=
  (LinearMap.dualMap_surjective_of_injective (joint_inj h)).comp (rowDual k V).surjective

theorem constrain_iff (a : I → X →ₗ[k] V) (B : Mat (Dual k V)) :
    B ∈ ker (constrain a) ↔
    (∀ i x, ∑ j, B i j (a j x) = 0) ∧ (∀ j y, ∑ i, B i j (a i y) = 0) := by
  have eval (p : (I → X) × (I → X)) :
      constrain a B p =
        (∑ i, ∑ j, B i j (a j (p.1 i))) + ∑ j, ∑ i, B i j (a i (p.2 j)) := by
    change rowDual k V B (joint a p) = _
    rw [rowDual_apply]
    simp only [joint,coe_mk,AddHom.coe_mk,map_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => B i j (a i (p.2 j)))]
  rw [mem_ker]
  constructor
  · intro hz
    constructor
    · intro i x
      have h := eval (Pi.single i x,0)
      rw [hz] at h
      simpa [Pi.single_apply,apply_ite] using h.symm
    · intro j y
      have h := eval (0,Pi.single j y)
      rw [hz] at h
      simpa [Pi.single_apply,apply_ite] using h.symm
  · rintro ⟨hr,hc⟩
    apply LinearMap.ext
    intro p
    rw [eval]
    simp [hr,hc]

theorem constrain_dim [FiniteDimensional k X] [FiniteDimensional k V] {a : I → X →ₗ[k] V}
    (h : apart a) :
    finrank k (ker (constrain a)) + 6 * finrank k X = 9 * finrank k V := by
  have e := (constrain a).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (constrain_onto h),finrank_top,Subspace.dual_finrank_eq,finrank_prod] at e
  simp [Mat,I,finrank_pi_fintype,Subspace.dual_finrank_eq] at e
  rw [add_comm,show 6 * finrank k X = 3 * finrank k X + 3 * finrank k X by ring,
      show 9 * finrank k V = 3 * (3 * finrank k V) by ring]
  exact e

theorem missing (i j : I) : ∃ t : I, t ≠ i ∧ t ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

def ctest (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] (i : I) : Q U Y →ₗ[k] C k U Y :=
  coord k U Y (unit k i)

theorem ctest_apart : apart (ctest k U Y) := by
  intro i j hij x y h
  change coord k U Y (unit k i) x + coord k U Y (unit k j) y = 0 at h
  rw [coord_apply,coord_apply,← map_add,← mem_ker,Submodule.ker_mkQ] at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,hti,htj⟩ := missing i j
  have he := congrArg (fun z : Rows U Y => (z t).1 t) hu
  have hu0 : u = 0 := by simpa [diag,col,outer_apply,unit,hti,htj] using he
  rw [hu0,map_zero] at hu
  exact ⟨by simpa [outer_apply,unit,hij] using (congrFun hu i).symm,
         by simpa [outer_apply,unit,hij.symm] using (congrFun hu j).symm⟩

def wtest (k : Type) [Field k] (i : I) : k →ₗ[k] W k :=
  LinearMap.toSpanSingleton k _ (unit k i)

theorem wtest_apart : apart (wtest k) := by
  intro i j hij x y h
  exact ⟨by simpa [wtest,unit,hij] using congrFun h i,
         by simpa [wtest,unit,hij.symm] using congrFun h j⟩

theorem dim₃ [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915) :
    finrank k (ker (constrain (ctest k U Y))) = 12249657 := by
  obtain ⟨hq,hc⟩ := dims hu hy
  have h := constrain_dim (ctest_apart (k:=k) (U:=U) (Y:=Y))
  rw [hc,hq] at h
  omega

theorem dim₄ : finrank k (ker (constrain (wtest k))) = 21 := by
  have h := constrain_dim (wtest_apart (k:=k))
  rw [finrank_self,finrank_pi,Fintype.card_fin] at h
  omega

end Ext12.Columns
