module

public import Ext12.First
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The linear systems for the two middle degrees of the balanced
tensor product. A small solution space forces the tested vectors to
span, without choosing an explicit generating set. -/
@[expose] public noncomputable section
namespace Ext12.Balance

open LinearMap Module Function

variable {k X U V : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V]

abbrev TwoForms (k U V : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] := (U →ₗ[k] Dual k V) × (U →ₗ[k] Dual k V)

def eqSpace (k : Type) [Field k] [Module k U] [Module k V]
    (op : X → U → V) : Submodule k (TwoForms k U V) where
  carrier := {p | ∀ x u v, p.1 v (op x u) = p.2 u (op x v)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb x u v
    exact congrArg₂ (· + ·) (ha x u v) (hb x u v)
  smul_mem' := by
    intro c a ha x u v
    exact congrArg (c * ·) (ha x u v)

def total (k : Type) [Field k] [Module k V] (op : X → U → V) :=
  ∀ f : Dual k V, (∀ x u, f (op x u) = 0) → f = 0

def emptySide (f : Dual k V) : Dual k U →ₗ[k] TwoForms k U V where
  toFun ψ := (ψ.smulRight f,0)
  map_add' a b := by ext <;> simp [add_mul]
  map_smul' c a := by ext <;> simp [mul_assoc]

theorem sub_finite {Z : Type} [AddCommGroup Z] [Module k Z] [Module.Finite k Z]
    (L : Submodule k Z) : Module.Finite k L := by infer_instance

theorem total_of_small [FiniteDimensional k U] [FiniteDimensional k V]
    (op : X → U → V) (h : finrank k (eqSpace k op) < finrank k U) :
    total k op := by
  intro f hf
  by_contra hn
  obtain ⟨z,hz⟩ : ∃ z, f z ≠ 0 := by
    contrapose! hn
    exact LinearMap.ext hn
  have hg (ψ : Dual k U) : emptySide f ψ ∈ eqSpace k op := by
    intro x u v
    change ψ v * f (op x u) = 0
    rw [hf,mul_zero]
  let g := (emptySide f).codRestrict (eqSpace k op) hg
  have hi : Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro ψ he
    apply LinearMap.ext
    intro u
    have ht : ψ u * f z = 0 := congrArg (fun p : eqSpace k op => p.val.1 u z) he
    exact (mul_eq_zero.mp ht).resolve_right hz
  have hd := sub_finite (k:=k) (Z:=TwoForms k U V) (eqSpace k op)
  have hc := finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq] at hc
  exact (not_le_of_gt h) hc

theorem two_forms_finite [FiniteDimensional k U] [FiniteDimensional k V]
    (op : X → U → V) : Module.Finite k ↥(eqSpace k op) :=
  sub_finite (k:=k) (Z:=TwoForms k U V) (eqSpace k op)

theorem form_size [FiniteDimensional k U] :
    finrank k (U →ₗ[k] Dual k U) = finrank k U * finrank k U := by
  rw [Module.finrank_linearMap,Subspace.dual_finrank_eq]

theorem cut {W Z L T : Type} [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    (a : T →ₗ[k] W) (b : T →ₗ[k] Z) (c : T →ₗ[k] L)
    (P : Submodule k W) (Q : Submodule k Z) [Module.Finite k P] [Module.Finite k Q]
    (ha : ∀ v, a v ∈ P) (hb : ∀ v, a v = 0 → b v ∈ Q)
    (hc : ∀ v, a v = 0 → b v = 0 → c v = 0 → v = 0) :
    finrank k T ≤ finrank k P + finrank k Q + finrank k L := by
  let b' := b.comp (ker a).subtype
  let c' := c.comp ((ker a).subtype.comp (ker b').subtype)
  have h1 : range a ≤ P := by rintro _ ⟨v,rfl⟩; exact ha v
  have h2 : range b' ≤ Q := by
    rintro _ ⟨v,rfl⟩
    exact hb _ (mem_ker.mp v.property)
  have h3 : Injective c' := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact Subtype.ext (Subtype.ext (hc v.val.val (mem_ker.mp v.val.property)
      (mem_ker.mp v.property) hv))
  have h4 := a.finrank_range_add_finrank_ker
  have h5 := b'.finrank_range_add_finrank_ker
  have h6 := Submodule.finrank_mono h1
  have h7 := Submodule.finrank_mono h2
  have h8 := finrank_le_finrank_of_injective h3
  omega

end Ext12.Balance
