module

public import Ext12.Socle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Relating powers of the maximal ideal to subspaces of the table. -/
@[expose] public noncomputable section
namespace Ext12.Table
open Module LinearMap Function IsLocalRing
variable {k Q P B S : Type} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S]
    (T : Table k Q P B S)

def power (i : ℕ) := (maximalIdeal T.R ^ i : Ideal T.R).restrictScalars k

def low₁ : (Q × P × B × S) →ₗ[k] T.R :=
  T.asLayers.symm.toLinearMap.comp (.inr k k _)
def low₂ : (P × B × S) →ₗ[k] T.R := T.low₁.comp (.inr k Q _)
def low₃ : (B × S) →ₗ[k] T.R := T.low₂.comp (.inr k P _)

theorem low₁_inj : Injective T.low₁ := by
  intro x y h
  exact congrArg (fun z => (T.asLayers z).2) h

theorem low₂_inj : Injective T.low₂ := by
  intro x y h
  exact congrArg (fun z => (T.asLayers z).2.2) h

theorem low₃_inj : Injective T.low₃ := by
  intro x y h
  exact congrArg (fun z => (T.asLayers z).2.2.2) h

theorem power_one : T.power 1 = range T.low₁ := by
  unfold power
  rw [pow_one]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨q,p,b,s,rfl⟩ := T.as_axis x ((T.mem_max x).mp hx)
    exact ⟨(q,p,b,s),rfl⟩
  · rintro _ ⟨⟨q,p,b,s⟩,rfl⟩
    exact T.axis_mem_max _ _ _ _

theorem power_two_le : T.power 2 ≤ range T.low₂ := by
  intro x hx
  change x ∈ maximalIdeal T.R ^ 2 at hx
  rw [pow_two] at hx
  refine Submodule.smul_induction_on hx ?_ (fun _ _ => (range T.low₂).add_mem)
  intro y hy z hz
  obtain ⟨q,p,b,s,rfl⟩ := T.as_axis y ((T.mem_max y).mp hy)
  obtain ⟨r,t,c,u,rfl⟩ := T.as_axis z ((T.mem_max z).mp hz)
  rw [smul_eq_mul,axis_mul]
  exact ⟨(_,_,_),rfl⟩

theorem power_three_le : T.power 3 ≤ range T.low₃ := by
  intro x hx
  change x ∈ maximalIdeal T.R ^ 3 at hx
  rw [pow_succ] at hx
  refine Submodule.smul_induction_on hx ?_ (fun _ _ => (range T.low₃).add_mem)
  intro y hy z hz
  obtain ⟨⟨p,b,s⟩,rfl⟩ := T.power_two_le hy
  obtain ⟨r,t,c,u,rfl⟩ := T.as_axis z ((T.mem_max z).mp hz)
  change T.axis 0 p b s * T.axis r t c u ∈ _
  rw [axis_mul,map_zero,LinearMap.zero_apply]
  exact ⟨(_,_),rfl⟩

theorem power_four_le : T.power 4 ≤ T.socle := by
  intro x hx y hy
  have he := Ideal.mul_mem_mul (show x ∈ maximalIdeal T.R ^ 4 from hx) hy
  rw [← pow_succ,T.fifth_power] at he
  exact he

/-- Dimension over k of the actual quotient of consecutive ideal powers. -/
def hilbert (i : ℕ) : ℕ :=
  finrank k (↥(T.power i) ⧸ (T.power (i+1)).comap (T.power i).subtype)

theorem hilbert_sub [FiniteDimensional k T.R] (i : ℕ) :
    T.hilbert i = finrank k (T.power i) - finrank k (T.power (i+1)) := by
  have he : T.power (i+1) ≤ T.power i :=
    Ideal.pow_le_pow_right (I:=maximalIdeal T.R) (Nat.le_succ i)
  have h := Submodule.finrank_quotient_add_finrank
    ((T.power (i+1)).comap (T.power i).subtype)
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe he)] at h
  exact Nat.eq_sub_of_add_eq h

theorem power_zero : T.power 0 = ⊤ := by
  unfold power
  rw [pow_zero,Ideal.one_eq_top]
  rfl

theorem power_stop {i : ℕ} (h : 5 ≤ i) : T.power i = ⊥ := by
  have ht := Ideal.pow_le_pow_right (I:=maximalIdeal T.R) h
  rw [T.fifth_power] at ht
  exact le_bot_iff.mp ht

end Ext12.Table
