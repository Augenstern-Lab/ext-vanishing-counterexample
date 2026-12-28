module

public import Ext12.Products

/-! The image argument in the full, nonhomogeneous multiplication table.
No associated graded comparison is needed in this direction. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Function Module
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
variable (D : Data k J S U Y) (A : Pairing k U Y)

def localOnto : Prop := ∀ j, Surjective (fun q => D.inc q j)

theorem top_layer (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) (z : Fourth k) : (0,0,z) ∈ D.imageSpace A := by
  classical
  obtain ⟨w,rfl⟩ := h₄ z
  let f : Fourth k →ₗ[k] Target k J S U Y :=
    (LinearMap.inr k _ _).comp (LinearMap.inr k _ _)
  change f (D.push4 w) ∈ D.imageSpace A
  simp only [push4,coe_mk,AddHom.coe_mk,map_sum,map_smul]
  exact Submodule.sum_mem _ fun h _ => Submodule.sum_mem _ fun l _ =>
    Submodule.sum_mem _ fun j _ => (D.imageSpace A).smul_mem _ (D.generate4 A h₂ hs j h l)

theorem drop (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) {x : Corners k J S} {y : Third k U Y} {z : Fourth k}
    (h : (x,y,z) ∈ D.imageSpace A) : (x,y,0) ∈ D.imageSpace A := by
  have e : (x,y,z) + (0,0,-z) = (x,y,0) :=
    Prod.ext (add_zero x) (Prod.ext (add_zero y) (add_neg_cancel z))
  exact e ▸ (D.imageSpace A).add_mem h (D.top_layer A h₂ hs h₄ (-z))

theorem third_atom (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) (ho : D.localOnto) (j : J) (h l : Bool)
    (f : Dual k (Perazzo.T k S)) : (0,D.ray3 j h l f,0) ∈ D.imageSpace A := by
  classical
  let m : Third k U Y →ₗ[k] Target k J S U Y :=
    (LinearMap.inr k _ _).comp (LinearMap.inl k _ _)
  let L := (D.imageSpace A).comap (m.comp (D.ray3 j h l))
  suffices L = ⊤ from show f ∈ L by rw [this]; exact Submodule.mem_top
  apply atom_span
  intro x p
  obtain ⟨q,rfl⟩ := ho j x
  obtain ⟨w,hw⟩ := D.generate3 A h₂ j h l q p
  exact D.drop A h₂ hs h₄ hw

theorem third_generated (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) (ho : D.localOnto) (v : Blocks3 k J S) :
    (0,D.push3 v,0) ∈ D.imageSpace A := by
  let m : Third k U Y →ₗ[k] Target k J S U Y :=
    (LinearMap.inr k _ _).comp (LinearMap.inl k _ _)
  change m (D.push3 v) ∈ D.imageSpace A
  simp only [push3,coe_mk,AddHom.coe_mk,map_sum]
  exact Submodule.sum_mem _ fun h _ => Submodule.sum_mem _ fun l _ =>
    Submodule.sum_mem _ fun j _ => D.third_atom A h₂ hs h₄ ho j h l _

theorem third_layer (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) (ho : D.localOnto) (ha : D.fills A)
    (z : Third k U Y) : (0,z,0) ∈ D.imageSpace A := by
  obtain ⟨n,v,rfl⟩ := ha z
  let w := D.piR A (D.tensors A n.val)
  have hw := D.record A w ⟨_,rfl⟩
  have e : D.qproj A w = 0 := (D.low A n.val).trans (mem_ker.mp n.property)
  rw [e] at hw
  have ht := D.drop A h₂ hs h₄ hw
  have hg := D.third_generated A h₂ hs h₄ ho v
  simpa only [Prod.mk_add_mk,add_zero] using
    (D.imageSpace A).add_mem ht hg

theorem actual_onto (h₂ : Surjective D.m₂) (hs : Fintype.card S = 64)
    (h₄ : Surjective D.push4) (ho : D.localOnto) (ha : D.fills A) :
    Surjective (D.piR A) := by
  intro z
  obtain ⟨n,hn⟩ := h₂ (D.qproj A z)
  let w := D.piR A (D.tensors A n)
  have hw := D.record A w ⟨_,rfl⟩
  have e : D.qproj A w = D.qproj A z := (D.low A n).trans hn
  rw [e] at hw
  have h₁ := D.third_layer A h₂ hs h₄ ho ha (D.cproj A z - D.cproj A w)
  have ht := D.top_layer A h₂ hs h₄ (D.tproj A z - D.tproj A w)
  have hr : D.encode A z ∈ D.imageSpace A := by
    change (D.qproj A z,D.cproj A z,D.tproj A z) ∈ _
    have t := (D.imageSpace A).add_mem ((D.imageSpace A).add_mem h₁ ht) hw
    simp only [Prod.mk_add_mk,zero_add,add_zero] at t
    rwa [show D.cproj A z - D.cproj A w + D.cproj A w = D.cproj A z from sub_add_cancel (D.cproj A z) (D.cproj A w),
      show D.tproj A z - D.tproj A w + D.tproj A w = D.tproj A z from sub_add_cancel (D.tproj A z) (D.tproj A w)] at t
  obtain ⟨x,hx⟩ := hr
  exact ⟨x,(D.split A).injective hx⟩

end Ext12.Columns.Params
