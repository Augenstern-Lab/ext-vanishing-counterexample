module

public import Ext12.CubicRank

/-! Restriction of the third-layer constraints to the column summands.
The kernel is precisely the part supported on the extra coordinates. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open Module LinearMap Function
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y]

def readColumns (z : Third k U Y) (v : U) : Cubes k :=
  fun i j n => (z.val i j).comp ((coord k U Y).flip (col k Y n v))

theorem read_clear (z : Third k U Y) (v : U) : readColumns z v ∈ Clear k := by
  obtain ⟨hr,hc⟩ := (constrain_iff _ _).mp z.property
  rw [clear_iff]
  refine ⟨fun j n => hc j (col k Y n v),fun i n => hr i (col k Y n v),?_⟩
  intro i j
  change ∑ n, z.val i j (coord k U Y (unit k n) (col k Y n v)) = 0
  rw [← map_sum,coord_relation,map_zero]

def restrictC : Third k U Y →ₗ[k] U →ₗ[k] Clear k :=
  LinearMap.mk₂ k (fun z v => ⟨readColumns z v,read_clear z v⟩)
    (by intros; rfl)
    (by intros; rfl)
    (by intros; apply Subtype.ext; funext i j n; apply LinearMap.ext; intro w
        simp [readColumns])
    (by intros; apply Subtype.ext; funext i j n; apply LinearMap.ext; intro w
        simp [readColumns])

theorem restrict_eq (z : Third k U Y) :
    restrictC z = 0 ↔ z ∈ supported k U Y := by
  constructor
  · intro h i j w x
    have he : (x,0) = ∑ n, col k Y n (x n) := by
      apply Prod.ext
      · funext n
        simp [Prod.fst_sum,col,Finset.sum_apply,Pi.single_apply]
      · simp [Prod.snd_sum,col]
    rw [he,map_sum,map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    have t := LinearMap.congr_fun h (x n)
    exact congrArg (fun a : Clear k => a.val i j n w) t
  · intro h
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i j n
    apply LinearMap.ext
    intro w
    exact h i j w (Pi.single n v)

namespace Params
variable (D : Data k J S U Y)

theorem decompose_col (j : J) (n : I) (v : U) :
    D.inc (col k Y n v) j =
      D.line j false n • D.u j false v + D.line j true n • D.u j true v := by
  fin_cases n <;> simp [inc,col,line,I,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 2 by decide]

theorem restrict_ray (j : J) (h l : Bool) (f : Dual k (Perazzo.T k S)) (v : U) :
    restrictC (D.ray3 j h l f) v =
      f (D.u j false v) • D.triple j h l false + f (D.u j true v) • D.triple j h l true := by
  apply Subtype.ext
  funext i b n
  apply LinearMap.ext
  intro w
  change (D.line j h i * D.line j l b) * f (D.view (coord k U Y w (col k Y n v)) j) =
    f (D.u j false v) * ((D.line j h i * D.line j l b * D.line j false n) * D.label j w) +
    f (D.u j true v) * ((D.line j h i * D.line j l b * D.line j true n) * D.label j w)
  rw [coherent,decompose_col]
  simp only [map_smul,map_add,smul_eq_mul]
  ring

def embedPair (j : J) : U × U →ₗ[k] Perazzo.T k S :=
  (D.u j false).coprod (D.u j true)

def separate : Prop := ∀ j, Injective (D.embedPair j)

theorem choose_dual (sep : D.separate) (j : J) (a b : Dual k U) :
    ∃ f : Dual k (Perazzo.T k S), ∀ v, f (D.u j false v) = a v ∧ f (D.u j true v) = b v := by
  obtain ⟨f,hf⟩ := dualMap_surjective_of_injective (sep j) (a.coprod b)
  have e (x y : U) : f (D.u j false x + D.u j true y) = a x + b y :=
    LinearMap.congr_fun hf (x,y)
  exact ⟨f,fun v => ⟨by simpa using e v 0,by simpa using e 0 v⟩⟩

end Params
end Ext12.Columns
