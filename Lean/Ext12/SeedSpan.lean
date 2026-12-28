module

public import Ext12.Middle

/-! Detecting functionals on the true syzygy and its balanced tensor
product. Only the quadratic product and the P-action are needed. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function Balance
open scoped TensorProduct
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

omit [Fintype J] in
theorem op₂_total (h : Surjective D.m₂) : total k D.op₂ := by
  intro f hf
  have he (v w : U) : D.m₂ (v ⊗ₜ[k] w) false = D.op₂ (col k Y (slot false) v) w := by
    funext l j
    change _ = (Perazzo.block k S).mu (D.inc (col k Y (slot false) v) j) (D.u j l w)
    rw [D.inc_slot]
    rfl
  have hz (t : U ⊗[k] U) : f (D.m₂ t false) = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul v w => rw [he,hf]
    | add x y hx hy => rw [map_add,Pi.add_apply,map_add,hx,hy,add_zero]
  apply LinearMap.ext
  intro p
  obtain ⟨t,ht⟩ := h (fun _ => p)
  exact (congrArg f (congrFun ht false)).symm.trans (hz t)

theorem detect (h₂ : Surjective D.m₂) (h₃ : total k (D.op₃ A))
    (f : Dual k (D.K A))
    (hu : ∀ u, f (D.seed A u) = 0)
    (hq : ∀ q u, f (D.actQ A q u) = 0)
    (hp : ∀ p u, f (D.actP A p u) = 0)
    (ht : ∀ t, D.topOnly A t → f t = 0) (x : D.K A) : f x = 0 := by
  have hb : f.comp (D.midIn A) = 0 := by
    apply h₃
    intro p u
    rw [LinearMap.comp_apply,← D.actP_eq,hp]
  have hbm (b : Mid k U Y) : f (D.midIn A b) = 0 := LinearMap.congr_fun hb b
  have hr : f.comp (D.secIn A) = 0 := by
    apply D.op₂_total h₂
    intro q u
    have he := hq q u
    rw [D.actQ_eq,map_add,hbm,add_zero] at he
    exact he
  have hpr (p : Sec k J S) : f (D.secIn A p) = 0 := LinearMap.congr_fun hr p
  obtain ⟨u,p,b,t,h,he⟩ := D.four_parts A x
  rw [he,map_add,map_add,map_add,hu,hpr,hbm,ht t h]
  simp

def pure : D.K A →ₗ[k] D.K A →ₗ[k] D.TensorK A :=
  LinearMap.mk₂ k (fun x y => x ⊗ₜ[(D.tbl A).R] y)
    (by intros; rw [TensorProduct.add_tmul])
    (by intros; rw [TensorProduct.smul_tmul'])
    (by intros; rw [TensorProduct.tmul_add])
    (by intro c x y; exact TensorProduct.tmul_smul (R:=(D.tbl A).R) c x y)

theorem tensor_detect (hu : 1 < finrank k U) (h₂ : Surjective D.m₂)
    (h₃ : total k (D.op₃ A)) (f : Dual k (D.TensorK A))
    (h : ∀ u x, f (D.pure A (D.seed A u) x) = 0) : f = 0 := by
  have hz (x y : D.K A) : f (D.pure A x y) = 0 := by
    refine D.detect A h₂ h₃ (f.comp ((D.pure A).flip y)) (fun u => h u y) ?_ ?_ ?_ x
    · intro q u
      change f (((D.tbl A).axis q 0 0 0 • D.seed A u) ⊗ₜ[(D.tbl A).R] y) = 0
      rw [TensorProduct.smul_tmul]
      exact h _ _
    · intro p u
      change f (((D.tbl A).axis 0 p 0 0 • D.seed A u) ⊗ₜ[(D.tbl A).R] y) = 0
      rw [TensorProduct.smul_tmul]
      exact h _ _
    · intro t ht
      change f (t ⊗ₜ[(D.tbl A).R] y) = 0
      rw [(D.top_tensor A hu t y ht).1,map_zero]
  apply LinearMap.ext
  intro t
  change f t = 0
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact hz x y
  | add x y hx hy => rw [map_add,hx,hy,add_zero]

end Ext12.Columns.Params
