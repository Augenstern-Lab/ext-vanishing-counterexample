module

public import Ext12.Intersection
public import Ext12.IncidenceMain

/-! The quadratic obstruction is the actual second coordinate of
the product of two elements of the first syzygy. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function Incidence
open scoped TensorProduct

variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

def pack (k J S : Type) [Field k] : (Output J S → k) →ₗ[k] Corners k J S where
  toFun x h l j p := x (j,h,l,p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] [Fintype S] [DecidableEq S] in
theorem pack_surjective : Surjective (pack k J S) :=
  fun z => ⟨fun p => z p.2.1 p.2.2.1 p.1 p.2.2.2,rfl⟩

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

def seed : U →ₗ[k] D.K A where
  toFun u := ⟨D.first A u,D.first_mem A u⟩
  map_add' u v := by
    apply Subtype.ext
    funext i
    change D.first A (u + v) i = D.first A u i + D.first A v i
    simp [first,Table.axis_add]
  map_smul' c u := by
    apply Subtype.ext
    funext i
    change D.first A (c • u) i = c • D.first A u i
    apply (D.tbl A).asLayers.injective
    rw [map_smul]
    simp [first,Table.axis_apply,Prod.smul_mk]

abbrev TensorK := (D.K A) ⊗[(D.tbl A).R] (D.K A)

def tensors : U ⊗[k] U →ₗ[k] D.TensorK A :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun u v => D.seed A u ⊗ₜ[(D.tbl A).R] D.seed A v)
    (by intros; rw [map_add,TensorProduct.add_tmul])
    (by intros; rw [map_smul,TensorProduct.smul_tmul'])
    (by intros; rw [map_add,TensorProduct.tmul_add])
    (by intro c u v; rw [map_smul]; exact TensorProduct.tmul_smul (R:=(D.tbl A).R) c (D.seed A u) (D.seed A v))

theorem pure_entry (u v : U) (i j : I) :
    (D.piR A (D.tensors A (u ⊗ₜ[k] v))).val i j = D.first A u i * D.first A v j :=
  Homology.rowProduct_tmul (D.K A) (D.seed A u) (D.seed A v) i j

def qproj : D.Jt A →ₗ[k] Corners k J S :=
  (LinearMap.fst k _ _).comp (D.encode A)

def m₂ : U ⊗[k] U →ₗ[k] Corners k J S :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun u v h l j => (Perazzo.block k S).mu (D.u j h u) (D.u j l v))
    (by intros; funext h l j; simp)
    (by intros; funext h l j; simp)
    (by intros; funext h l j; simp)
    (by intros; funext h l j; simp)

omit [Fintype J] [Fintype S] [DecidableEq S] in
theorem inc_slot (j : J) (h : Bool) (v : U) : D.inc (col k Y (slot h) v) j = D.u j h v := by
  cases h <;> simp [inc,col,slot,show (2 : I) ≠ 1 by decide,show (1 : I) ≠ 2 by decide]

theorem low (x : U ⊗[k] U) : D.qproj A (D.piR A (D.tensors A x)) = D.m₂ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul u v =>
    funext h l j
    change ((D.tbl A).asLayers ((D.piR A (D.tensors A (u ⊗ₜ[k] v))).val
      (slot h) (slot l))).2.2.1 j = _
    rw [pure_entry,first,first,Table.axis_mul,Table.axis_apply]
    change (Perazzo.block k S).mu (D.inc (col k Y (slot h) u) j)
      (D.inc (col k Y (slot l) v) j) = _
    rw [inc_slot,inc_slot]
    rfl

def input (u : U) : Input J S → k := fun p => D.u p.1 p.2.1 u p.2.2

theorem pack_eq [DecidableEq J] (u v : U) :
    pack k J S (quadratic (D.input u) (D.input v)) = D.m₂ (u ⊗ₜ[k] v) := by
  funext h l j p
  exact Perazzo.ordered_product (D.input u) (D.input v) j h l p

theorem m₂_onto [DecidableEq J] {F B : Type} [Field F] [Algebra F k] [Fintype B]
    (basis : B → U) (h : AlgebraicIndependent F (uncurry (D.input ∘ basis)))
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) (hb : Fintype.card B = 1323) :
    Surjective D.m₂ := by
  have he := quadratic_span_63 h hj hs hb
  have hl : Submodule.span k (Set.range (fun p : B × B =>
      quadratic (D.input (basis p.1)) (D.input (basis p.2)))) ≤
      (range D.m₂).comap (pack k J S) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact ⟨_,(D.pack_eq _ _).symm⟩
  intro z
  obtain ⟨x,rfl⟩ := pack_surjective z
  exact hl (show x ∈ _ from he.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule k _)))

theorem m₂_nullity [FiniteDimensional k U] (hu : finrank k U = 1323)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) (h : Surjective D.m₂) :
    finrank k (ker D.m₂) = 702009 := by
  have e := D.m₂.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h,finrank_top,dim₂ hj hs,Module.finrank_tensorProduct,hu] at e
  omega

end Params
end Ext12.Columns
