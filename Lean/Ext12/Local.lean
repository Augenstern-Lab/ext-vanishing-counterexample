module
public import Ext12.LayerRing
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section
noncomputable section
namespace Ext12.Table
open Unitization IsLocalRing Module
variable {k Q P B S : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S]
    (T : Table k Q P B S)

theorem nil_of_fst_zero {x : T.R} (h : x.fst = 0) : IsNilpotent x := by
  refine ⟨5, ?_⟩
  simpa only [pow_succ, pow_zero, one_mul] using T.fivefold x x x x x h h h h h

theorem unit_iff (x : T.R) : IsUnit x ↔ x.fst ≠ 0 := by
  constructor
  · intro h
    exact (h.map (fstHom k T.Rad)).ne_zero
  · intro h
    have u : IsUnit (inl x.fst : T.R) := IsUnit.map (algebraMap k T.R) (isUnit_iff_ne_zero.mpr h)
    have n : IsNilpotent (x.snd : T.R) := T.nil_of_fst_zero (fst_inr k _)
    have e := n.isUnit_add_left_of_commute u (Commute.all _ _)
    rwa [inl_fst_add_inr_snd_eq] at e

instance localRing : IsLocalRing T.R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    by_cases h : x.fst = 0
    · exact Or.inr (T.nil_of_fst_zero h).isUnit_one_sub
    · exact Or.inl ((T.unit_iff x).mpr h)

theorem mem_max (x : T.R) : x ∈ maximalIdeal T.R ↔ x.fst = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, T.unit_iff, not_not]

theorem kernel_fst : maximalIdeal T.R = RingHom.ker (fstHom k T.Rad).toRingHom := by
  ext x
  exact T.mem_max x

def residue : (T.R ⧸ maximalIdeal T.R) ≃+* k := by
  rw [T.kernel_fst]
  exact RingHom.quotientKerEquivOfSurjective (fun x => ⟨inl x, rfl⟩)

private theorem mul_induct {A : Type*} [CommRing A] {I J : Ideal A} {r : A}
    (hr : r ∈ I * J) {D : A → Prop}
    (mul : ∀ x ∈ I, ∀ y ∈ J, D (x*y))
    (add : ∀ x y, D x → D y → D (x+y)) : D r := by
  exact Submodule.smul_induction_on hr mul add

theorem fifth_power : maximalIdeal T.R ^ 5 = ⊥ := by
  apply le_bot_iff.mp
  rw [pow_succ, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  rw [pow_succ] at ha
  refine mul_induct ha (D := fun x => x * b = 0) ?_ (fun x y hx hy => by rw [add_mul, hx, hy, add_zero])
  intro c hc d hd
  rw [pow_succ] at hc
  refine mul_induct hc (D := fun x => x * d * b = 0) ?_ (fun x y hx hy => by rw [add_mul, add_mul, hx, hy, add_zero])
  intro e he f hf
  rw [pow_succ,pow_one] at he
  refine mul_induct he (D := fun x => x * f * d * b = 0) ?_ (fun x y hx hy => by rw [add_mul,add_mul,add_mul,hx,hy,add_zero])
  intro g hg i hi
  exact T.fivefold g i f d b ((T.mem_max g).mp hg) ((T.mem_max i).mp hi)
    ((T.mem_max f).mp hf) ((T.mem_max d).mp hd) ((T.mem_max b).mp hb)

/-- The fourth layer, as an actual linear subspace of the unitized algebra. -/
def topLayer : S →ₗ[k] T.R where
  toFun s := T.axis 0 0 0 s
  map_add' x y := by simp [axis_add]
  map_smul' c s := by
    simp only [RingHom.id_apply, axis, ← map_smul]
    simp [Prod.smul_mk]

theorem top_inj : Function.Injective T.topLayer := by
  intro s t h
  exact congrArg (fun z : T.R => (T.asLayers z).2.2.2.2) h

theorem top_zero {x : T.R} (h : x ∈ maximalIdeal T.R) (s : S) :
    x * T.topLayer s = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := T.as_axis x ((T.mem_max x).mp h)
  change _ * T.axis 0 0 0 s = 0
  simp [axis_mul]

theorem top_action (x : T.R) (s : S) : x * T.topLayer s = T.topLayer (x.fst • s) := by
  have h : (x.snd : T.R) ∈ maximalIdeal T.R := (T.mem_max _).mpr (fst_inr k _)
  calc
    _ = ((algebraMap k T.R) x.fst + (x.snd : T.R)) * T.topLayer s := by
      rw [Unitization.algebraMap_eq_inl, inl_fst_add_inr_snd_eq]
    _ = _ := by rw [add_mul, top_zero T h, add_zero, ← Algebra.smul_def, map_smul]


/-- The Baer obstruction. Already the fourth layer forces failure of
self-injectivity. No genericity or exact socle computation is used. -/
theorem not_self_injective [Module.Finite k S] (hd : 1 < finrank k S) :
    ¬ Module.Injective T.R T.R := by
  intro inj
  obtain ⟨s,hs⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := S)).mp
    (Nat.zero_lt_of_lt hd)
  let f := LinearMap.mulRight T.R (T.topLayer s)
  have surj : Function.Surjective (LinearMap.toSpanSingleton k S s) := by
    intro t
    let g := LinearMap.mulRight T.R (T.topLayer t)
    have hfg : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
      intro x hx
      have hx' : x * T.topLayer s = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
      rw [top_action] at hx'
      have hzero := T.top_inj (hx'.trans (map_zero T.topLayer).symm)
      have ha := (smul_eq_zero.mp hzero).resolve_right hs
      change x * T.topLayer t = 0
      rw [top_action, ha, zero_smul, map_zero]
    let q := LinearMap.liftOfSurjective f.surjective_rangeRestrict ⟨g,hfg⟩
    obtain ⟨l,hl⟩ := inj.out f.range.subtype f.range.subtype_injective q
    have hl' : l (f 1) = g 1 :=
      (hl (f.rangeRestrict 1)).trans (LinearMap.equivOfSurjective_apply _ hfg)
    change l (1 * T.topLayer s) = 1 * T.topLayer t at hl'
    rw [one_mul, one_mul] at hl'
    have h : T.topLayer s * l 1 = T.topLayer t := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, hl']
    rw [mul_comm, top_action] at h
    exact ⟨(l 1).fst, T.top_inj h⟩
  have bd := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_self] at bd
  exact hd.not_ge bd

end Ext12.Table
