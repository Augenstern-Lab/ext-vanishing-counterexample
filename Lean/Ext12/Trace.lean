module

public import Ext12.Correction
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The two-input trace quotient in dimension three. The order of indices
is first input, second input, then output. -/

@[expose] public section
noncomputable section
open LinearMap Module Function
namespace Ext12.Trace

abbrev I := Fin 3
abbrev Vec (k : Type*) := I → k
abbrev Raw (k : Type*) := I → I → I → k
variable {k : Type*} [Field k]

def flip (k : Type*) [Field k] : Raw k →ₗ[k] Raw k where
  toFun F i j a := F j i a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flip_apply (F : Raw k) (i j a : I) : flip k F i j a = F j i a := rfl

theorem flip_sq : Involutive (flip k) := fun _ => rfl

def left (k : Type*) [Field k] : Raw k →ₗ[k] Vec k where
  toFun F j := ∑ i, F i j i
  map_add' F G := by ext j; simp [Finset.sum_add_distrib]
  map_smul' c F := by ext j; simp [Finset.mul_sum]

def right (k : Type*) [Field k] : Raw k →ₗ[k] Vec k :=
  (left k).comp (flip k)

def insertTr (k : Type*) [Field k] : (Vec k × Vec k) →ₗ[k] Raw k where
  toFun p i j a := (if a = i then p.1 j else 0) + (if a = j then p.2 i else 0)
  map_add' p q := by
    ext i j a
    simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]
    split_ifs <;> abel
  map_smul' c p := by
    ext i j a
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add]
    split_ifs <;> simp

@[simp] theorem left_insert (p : Vec k × Vec k) (j : I) :
    left k (insertTr k p) j = 3 * p.1 j + p.2 j := by
  change (∑ i : I, ((if i = i then p.1 j else 0) + (if i = j then p.2 i else 0))) = _
  simp [Finset.sum_add_distrib, I]

theorem flip_insert (p : Vec k × Vec k) :
    flip k (insertTr k p) = insertTr k p.swap := by
  ext i j a
  exact add_comm _ _

@[simp] theorem right_insert (p : Vec k × Vec k) (i : I) :
    right k (insertTr k p) i = 3 * p.2 i + p.1 i := by
  change left k (flip k (insertTr k p)) i = _
  rw [flip_insert, left_insert]
  rfl

def removeTr (k : Type*) [Field k] : Raw k →ₗ[k] (Vec k × Vec k) :=
  ((8 : k)⁻¹ • ((3 : k) • left k - right k)).prod
    ((8 : k)⁻¹ • ((3 : k) • right k - left k))

@[simp] theorem remove_fst (F : Raw k) (j : I) :
    (removeTr k F).1 j = 8⁻¹ * (3 * left k F j - right k F j) := rfl

@[simp] theorem remove_snd (F : Raw k) (j : I) :
    (removeTr k F).2 j = 8⁻¹ * (3 * right k F j - left k F j) := rfl

def project (k : Type*) [Field k] : Raw k →ₗ[k] Raw k :=
  LinearMap.id - (insertTr k).comp (removeTr k)

theorem project_formula (F : Raw k) :
    project k F = F - insertTr k (removeTr k F) := rfl

theorem remove_flip (F : Raw k) :
    removeTr k (flip k F) = (removeTr k F).swap := rfl

theorem project_flip (F : Raw k) :
    project k (flip k F) = flip k (project k F) := by
  rw [project_formula, project_formula, map_sub, flip_insert, remove_flip]

variable [CharZero k]

@[simp] theorem remove_insert (p : Vec k × Vec k) : removeTr k (insertTr k p) = p := by
  apply Prod.ext <;> ext i <;> simp only [remove_fst,remove_snd,left_insert,right_insert] <;> ring

theorem insert_injective : Injective (insertTr k) :=
  (show LeftInverse (removeTr k) (insertTr k) from remove_insert).injective

@[simp] theorem project_insert (p : Vec k × Vec k) : project k (insertTr k p) = 0 := by
  rw [project_formula, remove_insert, sub_self]

theorem ker_project : ker (project k) = range (insertTr k) := by
  ext F
  change project k F = 0 ↔ ∃ p, insertTr k p = F
  constructor
  · rw [project_formula, sub_eq_zero]
    exact fun h => ⟨_,h.symm⟩
  · rintro ⟨p,rfl⟩
    exact project_insert p

@[simp] theorem left_project (F : Raw k) : left k (project k F) = 0 := by
  rw [project_formula, map_sub]
  ext i
  simp only [Pi.sub_apply,Pi.zero_apply,left_insert,remove_fst,remove_snd]
  ring

@[simp] theorem right_project (F : Raw k) : right k (project k F) = 0 := by
  change left k (flip k (project k F)) = 0
  rw [← project_flip, left_project]

@[simp] theorem project_twice (F : Raw k) : project k (project k F) = project k F := by
  have step := congrArg (project k) (project_formula F)
  rwa [map_sub, project_insert, sub_zero] at step

theorem dim_project : finrank k (range (project k)) = 21 := by
  have h := (project k).finrank_range_add_finrank_ker
  rw [ker_project, LinearMap.finrank_range_of_inj insert_injective] at h
  simp [Raw, Vec, I, Module.finrank_prod, Module.finrank_pi_fintype] at h
  omega

end Ext12.Trace
