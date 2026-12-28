module
public import Ext12.Cubic

/-! The four-parameter pairing of the correction translates into the
individual multiplication entries without a rank or descent assumption. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Pairing
open LinearMap Module
open scoped TensorProduct
variable {k U Y T J : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
  [AddCommGroup T] [Module k T]

abbrev E (k : Type*) [Field k] := range (Trace.project k)

theorem cells_expand (F : Trace.Raw k) :
    ∑ i, ∑ j, cell k i j (F i j) = F := by
  funext a b c
  simp [Finset.sum_apply,cell_at]

theorem evaluation (A : Pairing k U Y) (D : Params k J T U Y) (u v : U)
    (z : Q U Y) (F : Trace.Raw k) :
    (∑ i, ∑ j, (A.cubic D).delta (col k Y i u) (col k Y j v) (D.frame.a (F i j) z)) =
      A.f u v z.2 F := by
  simp only [correction_entry, ← map_sum, cells_expand]

variable [CharZero k]

abbrev Coeff (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] := U →ₗ[k] U →ₗ[k] Y →ₗ[k] Dual k (Trace.Raw k)

def projected (H : Coeff k U Y) : Coeff k U Y :=
  LinearMap.mk₂ k (fun u v =>
    (Trace.project k).dualMap.comp (H u v) +
      (Trace.flip k).dualMap.comp ((Trace.project k).dualMap.comp (H v u)))
    (by intros; ext; simp; abel) (by intros; ext; simp)
    (by intros; ext; simp; abel) (by intros; ext; simp)

def fromCoefficients (H : Coeff k U Y) : Pairing k U Y where
  f := projected H
  swap u v y F := by
    change H u v y (Trace.project k F) + H v u y (Trace.project k (Trace.flip k F)) =
      H v u y (Trace.project k (Trace.flip k F)) + H u v y (Trace.project k F)
    exact add_comm .. 
  trace u v y p := by
    change H u v y (Trace.project k (Trace.insertTr k p)) +
       H v u y (Trace.project k (Trace.flip k (Trace.insertTr k p))) = 0
    rw [Trace.flip_insert,Trace.project_insert,Trace.project_insert,map_zero,map_zero,add_zero]

/-- One can prescribe every invariant pairing, despite both symmetrizations. -/
theorem realize (A : Pairing k U Y) :
    ∃ H : Coeff k U Y, fromCoefficients H = A := by
  refine ⟨(2 : k)⁻¹ • A.f, ?_⟩
  have extpair : ∀ a b : Pairing k U Y, a.f = b.f → a = b := by
    rintro ⟨x,hx,tx⟩ ⟨y,hy,ty⟩ h
    change x = y at h
    subst y
    rfl
  apply extpair
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro F
  have he (x z : U) (G : Trace.Raw k) :
      A.f x z y (Trace.project k G) = A.f x z y G := by
    rw [Trace.project_formula,map_sub,A.trace,sub_zero]
  change (2 : k)⁻¹ * A.f u v y (Trace.project k F) +
    (2 : k)⁻¹ * A.f v u y (Trace.project k (Trace.flip k F)) = A.f u v y F
  rw [he, he, ← A.swap u v, ← mul_add, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

def restrictPairing (g : (U ⊗[k] U) →ₗ[k] Dual k (Y ⊗[k] E k)) :
    Coeff k U Y :=
  LinearMap.mk₂ k (fun u v => (Trace.project k).rangeRestrict.dualMap.comp (TensorProduct.curry (g (u ⊗ₜ[k] v))))
    (by intros; ext; simp [TensorProduct.add_tmul]) (by intros; ext; simp [TensorProduct.smul_tmul,TensorProduct.tmul_smul])
    (by intros; ext; simp [TensorProduct.tmul_add]) (by intros; ext; simp [TensorProduct.tmul_smul])

def fromInvariant (g : (U ⊗[k] U) →ₗ[k] Dual k (Y ⊗[k] E k))
    (inv : ∀ u v y e, g (u ⊗ₜ[k] v) (y ⊗ₜ[k] e) =
        g (v ⊗ₜ[k] u) (y ⊗ₜ[k] Trace.quotientFlip k e)) : Pairing k U Y where
  f := restrictPairing g
  swap u v y F := by
    have he : (Trace.project k).rangeRestrict (Trace.flip k F) =
        Trace.quotientFlip k ((Trace.project k).rangeRestrict F) :=
      Subtype.ext (Trace.project_flip F)
    change g (u ⊗ₜ[k] v) (y ⊗ₜ[k] (Trace.project k).rangeRestrict F) =
      g (v ⊗ₜ[k] u) (y ⊗ₜ[k] (Trace.project k).rangeRestrict (Trace.flip k F))
    rw [he,inv u v]
  trace u v y p := by
    have he : (Trace.project k).rangeRestrict (Trace.insertTr k p) = 0 :=
      Subtype.ext (Trace.project_insert p)
    change g (u ⊗ₜ[k] v) (y ⊗ₜ[k] (Trace.project k).rangeRestrict (Trace.insertTr k p)) = 0
    rw [he,TensorProduct.tmul_zero,map_zero]

end Ext12.Columns.Pairing
