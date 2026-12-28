module

public import Ext12.MidBasis

/-! Both ordered bilinear forms have coordinates, with no
assumption on the image of the actual multiplication. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Module Function LinearMap Balance

def readForm (s : Bool) : Unknown →ₗ[ℚ] (UV →ₗ[ℚ] Coefs) where
  toFun x := functionOf x s
  map_add' x y := by
    apply (Pi.basisFun ℚ Cols).ext
    intro v
    rw [Pi.basisFun_apply]
    change functionOf (x+y) s (vec v) = functionOf x s (vec v) + functionOf y s (vec v)
    rw [function_vec,function_vec,function_vec]
    rfl
  map_smul' c x := by
    apply (Pi.basisFun ℚ Cols).ext
    intro v
    rw [Pi.basisFun_apply]
    change functionOf (c • x) s (vec v) = c • functionOf x s (vec v)
    rw [function_vec,function_vec]
    rfl

variable (t : Coefs →ₗ[ℚ] Info)

def side (s : Bool) : Unknown →ₗ[ℚ] (UV →ₗ[ℚ] Info) where
  toFun x := t.comp (readForm s x)
  map_add' x y := by rw [map_add,LinearMap.comp_add]
  map_smul' c x := by rw [map_smul,LinearMap.comp_smul,RingHom.id_apply]

def liftForms : Unknown →ₗ[ℚ] TwoForms ℚ UV BV := (side t false).prod (side t true)

theorem side_apply (x : Unknown) (s : Bool) (v : UV) :
    side t s x v = t (functionOf x s v) := rfl

theorem side_vec (x : Unknown) (s : Bool) (v : Cols) :
    side t s x (vec v) = t (slice x s v) := by
  change t (functionOf x s (vec v)) = _
  rw [function_vec]

theorem lift_onto (ht : Surjective t) : Surjective (liftForms t) := by
  intro p
  let f : Bool → UV →ₗ[ℚ] Info := fun s => if s then p.2 else p.1
  choose z hz using fun s v => ht (f s (vec v))
  let x : Unknown := fun a => z a.1 a.2.1 a.2.2
  have he (s : Bool) : side t s x = f s := by
    apply (Pi.basisFun ℚ Cols).ext
    intro v
    rw [Pi.basisFun_apply]
    change side t s x (vec v) = f s (vec v)
    rw [side_vec]
    exact hz s v
  exact ⟨x,Prod.ext (he false) (he true)⟩

end Ext12.Explicit.Grouped
