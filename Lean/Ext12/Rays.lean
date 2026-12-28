module

public import Ext12.LayerSigns

/-! The elementary tensors supported at a block. The cubic and quartic
families live in the actual simultaneous contraction kernels. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function Character
variable {k X V U Y J S : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y]

def dyad (x y : W k) : V →ₗ[k] Mat V where
  toFun v i j := (x i * y j) • v
  map_add' _ _ := by funext i j; simp [smul_add]
  map_smul' c v := by funext i j; exact smul_comm _ c v

theorem dyad_turn (x y : W k) (v : V) :
    turn k I V (dyad x y v) = dyad y x v := by
  funext i j
  exact congrArg (fun c : k => c • v) (mul_comm (x j) (y i))

theorem dyad_mem {a : I → X →ₗ[k] V} (x y : W k) (f : Dual k V)
    (hx : ∀ z, ∑ i, x i * f (a i z) = 0) (hy : ∀ z, ∑ i, y i * f (a i z) = 0) :
    dyad x y f ∈ ker (constrain a) := by
  rw [constrain_iff]
  constructor
  · intro i z
    change ∑ j, (x i * y j) * f (a j z) = 0
    rw [show (∑ j, x i * y j * f (a j z)) = x i * ∑ j, y j * f (a j z) by
      simp [Finset.mul_sum,mul_assoc],hy,mul_zero]
  · intro j z
    change ∑ i, (x i * y j) * f (a i z) = 0
    simpa [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using
      congrArg (y j * ·) (hx z)

namespace Params
variable (D : Data k J S U Y)

def line (j : J) (h : Bool) : W k :=
  if h then ![-D.b j,0,1] else ![-D.a j,1,0]

theorem line_at (j : J) (h l : Bool) : D.line j h (slot l) = if l = h then 1 else 0 := by
  cases h <;> cases l <;> rfl

theorem line_sum (j : J) (h : Bool) :
    ∑ i, D.line j h i * D.label j (unit k i) = 0 := by
  cases h <;> simp [line,label,unit,I,Fin.sum_univ_three,Pi.single_apply]

def atBlock (j : J) : C k U Y →ₗ[k] Perazzo.T k S :=
  (LinearMap.proj j : (J → Perazzo.T k S) →ₗ[k] Perazzo.T k S).comp D.view

theorem atBlock_rule (j : J) (i : I) (q : Q U Y) :
    D.atBlock j (ctest k U Y i q) = D.label j (unit k i) • D.inc q j :=
  D.coherent _ _ _

theorem ray3_aux (j : J) (h : Bool) (f : Dual k (Perazzo.T k S)) (q : Q U Y) :
    ∑ i, D.line j h i * (f.comp (D.atBlock j)) (ctest k U Y i q) = 0 := by
  simp only [LinearMap.comp_apply,D.atBlock_rule,map_smul,smul_eq_mul,← mul_assoc,
    ← Finset.sum_mul,D.line_sum,zero_mul]

def ray3 (j : J) (h l : Bool) : Dual k (Perazzo.T k S) →ₗ[k] Third k U Y :=
  ((dyad (D.line j h) (D.line j l)).comp (D.atBlock j).dualMap).codRestrict _
    (fun f => dyad_mem _ _ _ (D.ray3_aux j h f) (D.ray3_aux j l f))

theorem ray4_aux (j : J) (h : Bool) (x : k) :
    ∑ i, D.line j h i * D.label j (wtest k i x) = 0 := by
  simp only [wtest,toSpanSingleton_apply,map_smul,smul_eq_mul,mul_left_comm _ x,
    ← Finset.mul_sum,D.line_sum,mul_zero]

def ray4 (j : J) (h l : Bool) : Fourth k :=
  ⟨dyad (D.line j h) (D.line j l) (D.label j),
    dyad_mem _ _ _ (D.ray4_aux j h) (D.ray4_aux j l)⟩

theorem ray3_turn (j : J) (h l : Bool) (f : Dual k (Perazzo.T k S)) :
    onThird k U Y (D.ray3 j h l f) = D.ray3 j l h f :=
  Subtype.ext (dyad_turn (D.line j h) (D.line j l) (f.comp (D.atBlock j)))

abbrev Blocks3 (k J S : Type) [Field k] :=
  Bool → Bool → J → Dual k (Perazzo.T k S)

variable [Fintype J]

def push3 : Blocks3 k J S →ₗ[k] Third k U Y where
  toFun x := ∑ h, ∑ l, ∑ j, D.ray3 j h l (x h l j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

theorem push3_turn (x : Blocks3 k J S) :
    D.push3 (turn k Bool _ x) = onThird k U Y (D.push3 x) := by
  simp only [push3,turn,coe_mk,AddHom.coe_mk,map_sum,ray3_turn]
  rw [Finset.sum_comm]

def push4 : (Bool → Bool → J → k) →ₗ[k] Fourth k where
  toFun x := ∑ h, ∑ l, ∑ j, x h l j • D.ray4 j h l
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]

end Params
end Ext12.Columns
