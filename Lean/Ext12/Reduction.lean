module

public import Ext12.Correction

/-! The row-column intersection: first the image, then the kernel.
The two quotient coordinates are the quadratic layer and the obstruction
in the cubic layer. Their kernel consists of the already generated layers. -/

@[expose] public section
noncomputable section
open LinearMap Module Function
namespace Ext12.Reduction

variable {k M J X Y P W : Type*} [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup J] [Module k J]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup P] [Module k P] [AddCommGroup W] [Module k W]

theorem surjective_of_correction
    (π : M →ₗ[k] J) (lift : X →ₗ[k] M) (proj : J →ₗ[k] P) (red : J →ₗ[k] W)
    (m₂ : X →ₗ[k] P) (h₂ : Surjective m₂)
    (low : ∀ x, proj (π (lift x)) = m₂ x)
    (old : ∀ z, proj z = 0 → red z = 0 → z ∈ range π)
    (fill : ∀ w, ∃ x : ker m₂, red (π (lift x)) = w) :
    Surjective π := by
  intro z
  obtain ⟨x,hx⟩ := h₂ (proj z)
  obtain ⟨y,hy⟩ := fill (red (z - π (lift x)))
  let v := z - π (lift x) - π (lift y)
  have v₀ : proj v = 0 := by
    dsimp only [v]
    rw [map_sub, map_sub, low, low, hx, sub_self, show m₂ y = 0 from y.property, sub_zero]
  have v₁ : red v = 0 := by
    dsimp only [v]
    rw [map_sub, hy, sub_self]
  obtain ⟨u,hu⟩ := old v v₀ v₁
  refine ⟨u + lift y + lift x, ?_⟩
  rw [map_add, map_add, hu]
  dsimp only [v]
  rw [sub_add_cancel, sub_add_cancel]

theorem bijective_of_size [FiniteDimensional k M] [FiniteDimensional k J]
    (π : M →ₗ[k] J) (hs : Surjective π) (hd : finrank k M ≤ finrank k J) :
    Bijective π :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hd.antisymm (LinearMap.finrank_le_finrank_of_surjective hs))).mpr hs, hs⟩

/-- This form does not identify the filtration on the tensor product with
the one induced from the free ambient module. -/
theorem four_bounds [FiniteDimensional k M] [FiniteDimensional k J]
    (π : M →ₗ[k] J) (hs : Surjective π)
    (A B C : Submodule k M) (hBA : B ≤ A) (hCB : C ≤ B)
    (deg₂ : finrank k (M ⧸ A) ≤ 1750329)
    (deg₃ : finrank k (A ⧸ B.comap A.subtype) ≤ 11547648)
    (deg₄ : finrank k (B ⧸ C.comap B.subtype) ≤ 21)
    (deg₅ : finrank k C = 0)
    (target : finrank k J = 13297998) : Bijective π := by
  have a := Submodule.finrank_quotient_add_finrank A
  have b := Submodule.finrank_quotient_add_finrank (B.comap A.subtype)
  have c := Submodule.finrank_quotient_add_finrank (C.comap B.subtype)
  have hB := (Submodule.comapSubtypeEquivOfLe hBA).finrank_eq
  have hC := (Submodule.comapSubtypeEquivOfLe hCB).finrank_eq
  apply bijective_of_size π hs
  omega


theorem surjective_from_perfect
    (π : M →ₗ[k] J) (lift : X →ₗ[k] M) (proj : J →ₗ[k] P) (red : J →ₗ[k] W)
    (m₂ : X →ₗ[k] P) (h₂ : Surjective m₂)
    (low : ∀ x, proj (π (lift x)) = m₂ x)
    (old : ∀ z, proj z = 0 → red z = 0 → z ∈ range π)
    (j : Dual k W →ₗ[k] Y) (a : X →ₗ[k] Dual k Y) (e : ker m₂ ≃ₗ[k] W)
    (realize : ∀ (v : ker m₂) (f : Dual k W), a v (j f) = f (red (π (lift v))))
    (perfect : ∀ (v : ker m₂) (f : Dual k W), a v (j f) = f (e v)) :
    Surjective π := by
  apply surjective_of_correction π lift proj red m₂ h₂ low old
  intro w
  obtain ⟨v,rfl⟩ := e.surjective w
  refine ⟨v, sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro f
  rw [map_sub, ← realize, perfect, sub_self]

/-- The obstruction pairing may change the balanced quotient. The proof
requires only a uniform upper bound, not a fixed domain across the family.
For each admissible pairing its own tensor square may be used. -/
theorem corrected_product
    [FiniteDimensional k (X)] [FiniteDimensional k W]
    (m₂ : X →ₗ[k] P) (h₂ : Surjective m₂)
    (s : ker m₂ →ₗ[k] ker m₂) (t : W →ₗ[k] W) (sx : X →ₗ[k] X) (ty : Y →ₗ[k] Y)
    (hs : Involutive s) (ht : Involutive t)
    (sx2 : Involutive sx) (ty2 : Involutive ty) (h2 : (2 : k) ≠ 0)
    (j : Dual k W →ₗ[k] Y) (hj : Injective j)
    (si : ∀ v : ker m₂, sx v = s v) (tj : ∀ f, ty (j f) = j (t.dualMap f))
    (hp : finrank k (Correction.plus s) = finrank k (Correction.plus t))
    (hm : finrank k (Correction.minus s) = finrank k (Correction.minus t)) :
    ∃ a : X →ₗ[k] Dual k Y, (∀ x y, a (sx x) (ty y) = a x y) ∧
      ∀ {D : Type*} [AddCommGroup D] [Module k D] [FiniteDimensional k D]
        {C : Type*} [AddCommGroup C] [Module k C] [FiniteDimensional k C]
        (π : D →ₗ[k] C) (lift : X →ₗ[k] D) (proj : C →ₗ[k] P) (red : C →ₗ[k] W),
      (∀ x, proj (π (lift x)) = m₂ x) →
      (∀ z, proj z = 0 → red z = 0 → z ∈ range π) →
      (∀ (v : ker m₂) (f : Dual k W), a v (j f) = f (red (π (lift v)))) →
      finrank k D ≤ finrank k C → Bijective π := by
  obtain ⟨a,e,ha,hres⟩ := Correction.perfect_correction s t sx ty hs ht sx2 ty2 h2
    (ker m₂).subtype (ker m₂).subtype_injective j hj si tj hp hm
  refine ⟨a,ha,?_⟩
  intro D _ _ _ C _ _ _ π lift proj red low old realize bound
  exact bijective_of_size π
    (surjective_from_perfect π lift proj red m₂ h₂ low old j a e realize hres) bound

end Ext12.Reduction
