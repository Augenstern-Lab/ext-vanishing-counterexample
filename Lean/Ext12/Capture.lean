module

public import Ext12.SeedSpan

/-! Restrict a balanced functional to ordered pairs of complementary
layers. Right and left must be kept separate. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function Balance
open scoped TensorProduct
variable {k U Y J S V : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
    [AddCommGroup V] [Module k V]
variable (D : Data k J S U Y) (A : Pairing k U Y)

def observePair (m : D.K A →ₗ[k] D.K A →ₗ[k] D.TensorK A) (i : V →ₗ[k] D.K A) :
    Dual k (D.TensorK A) →ₗ[k] (U →ₗ[k] Dual k V) where
  toFun f := LinearMap.mk₂ k (fun u v => f (m (D.seed A u) (i v)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  map_add' _ _ := by apply LinearMap.ext; intro u; apply LinearMap.ext; intro v; rfl
  map_smul' _ _ := by apply LinearMap.ext; intro u; apply LinearMap.ext; intro v; rfl

def capture (i : V →ₗ[k] D.K A) : Dual k (D.TensorK A) →ₗ[k] TwoForms k U V :=
  (D.observePair A (D.pure A).flip i).prod (D.observePair A (D.pure A) i)

abbrev level4 := D.capture A (V:=↥(Mid k U Y)) (D.midIn A)
abbrev level3 := D.capture A (D.secIn A)
abbrev level2 := D.observePair A (D.pure A) (D.seed A)

theorem cap_left {i : V →ₗ[k] D.K A} {f : Dual k (D.TensorK A)} (h : D.capture A i f = 0)
    (v : V) (u : U) : f (D.pure A (i v) (D.seed A u)) = 0 :=
  congrArg (fun p : TwoForms k U V => p.1 u v) h

theorem cap_right {i : V →ₗ[k] D.K A} {f : Dual k (D.TensorK A)} (h : D.capture A i f = 0)
    (u : U) (v : V) : f (D.pure A (D.seed A u) (i v)) = 0 :=
  congrArg (fun p : TwoForms k U V => p.2 u v) h

theorem balance (r : (D.tbl A).R) (u v : U) :
    D.pure A (r • D.seed A u) (D.seed A v) = D.pure A (D.seed A u) (r • D.seed A v) :=
  TensorProduct.smul_tmul ..

abbrev system4 := eqSpace k (D.op₃ A)
abbrev system3 := eqSpace k D.op₂

theorem capture4 (f : Dual k (D.TensorK A)) : D.level4 A f ∈ D.system4 A := by
  intro p u v
  change f (D.pure A (D.midIn A (D.op₃ A p u)) (D.seed A v)) =
    f (D.pure A (D.seed A u) (D.midIn A (D.op₃ A p v)))
  rw [← D.actP_eq,← D.actP_eq]
  exact congrArg f (D.balance A ((D.tbl A).axis 0 p 0 0) u v)

theorem capture3 (f : Dual k (D.TensorK A)) (hf : D.level4 A f = 0) :
    D.level3 A f ∈ D.system3 := by
  intro q u v
  have h : f (D.pure A (D.actQ A q u) (D.seed A v)) =
      f (D.pure A (D.seed A u) (D.actQ A q v)) :=
    congrArg f (D.balance A ((D.tbl A).axis q 0 0 0) u v)
  rw [D.actQ_eq A q u,D.actQ_eq A q v,map_add,LinearMap.add_apply,map_add,map_add,map_add,
    D.cap_left A hf,D.cap_right A hf,add_zero,add_zero] at h
  exact h

theorem capture_detect (hu : 1 < finrank k U) (h₂ : Surjective D.m₂)
    (h₃ : total k (D.op₃ A)) (f : Dual k (D.TensorK A))
    (ha : D.level4 A f = 0) (hb : D.level3 A f = 0) (hc : D.level2 A f = 0) : f = 0 := by
  apply D.tensor_detect A hu h₂ h₃ f
  intro u y
  obtain ⟨v,p,b,t,ht,h⟩ := D.four_parts A y
  have hv : f (D.pure A (D.seed A u) (D.seed A v)) = 0 :=
    congrArg (fun g : U →ₗ[k] Dual k U => g u v) hc
  have hz : D.pure A (D.seed A u) t = 0 := (D.top_tensor A hu t _ ht).2
  rw [h,map_add,map_add,map_add,map_add,map_add,map_add,hv,
    D.cap_right A hb,D.cap_right A ha,hz,map_zero]
  simp

end Ext12.Columns.Params
