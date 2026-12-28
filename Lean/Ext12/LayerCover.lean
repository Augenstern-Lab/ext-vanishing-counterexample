module

public import Ext12.Socle
public import Ext12.HomologyCover

/-! The cover is over the actual algebra, not its associated graded algebra.
The correction disappears from the *second* product's top component. -/

@[expose] public noncomputable section
namespace Ext12.Table
open Module LinearMap Function Homology
variable {k Q P B S I : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S]
    (T : Table k Q P B S)

def high : T.R →ₗ[k] S where
  toFun x := (T.asLayers x).2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem high_mul (x y : T.R) :
    T.high (x*y) =
      (T.asLayers x).1 • (T.asLayers y).2.2.2.2 +
      (T.asLayers y).1 • (T.asLayers x).2.2.2.2 +
      (T.pp (T.asLayers x).2.2.1 (T.asLayers y).2.2.1 +
       T.qb (T.asLayers x).2.1 (T.asLayers y).2.2.2.1 +
       T.qb (T.asLayers y).2.1 (T.asLayers x).2.2.2.1) := rfl

theorem high_detect [Nontrivial S] (hp : T.Perfect) (x : T.R)
    (hx : ∀ y, T.high (x*y) = 0) : x = 0 := by
  obtain ⟨s₀,hs₀⟩ := exists_ne (0 : S)
  rcases e : T.asLayers x with ⟨a,q,p,b,s⟩
  have z := hx (T.axis 0 0 0 s₀)
  rw [high_mul,e,axis_apply] at z
  have ha : a = 0 := (smul_eq_zero.mp (show a • s₀ = 0 by simpa using z)).resolve_right hs₀
  have hq : q = 0 := hp.left q fun c => by
    simpa [high_mul,e,axis_apply] using hx (T.axis 0 0 c 0)
  have hP : p = 0 := hp.middle p fun r => by
    simpa [high_mul,e,axis_apply] using hx (T.axis 0 r 0 0)
  have hB : b = 0 := hp.right b fun u => by
    simpa [high_mul,e,axis_apply] using hx (T.axis u 0 0 0)
  have hs : s = 0 := by
    have h := hx 1
    rw [mul_one] at h
    change (T.asLayers x).2.2.2.2 = 0 at h
    rwa [e] at h
  apply T.asLayers.injective
  rw [map_zero,e,ha,hq,hP,hB,hs]
  rfl

variable (formsS : I → Dual k S)

def forms (i : I) : Dual k T.R := (formsS i).comp T.high

variable [Fintype I] [DecidableEq I]

abbrev presentation := cover (T.forms formsS)

theorem presentation_surj [Nontrivial S] [FiniteDimensional k T.R] (hp : T.Perfect)
    (sep : ∀ s, (∀ i, formsS i s = 0) → s = 0) :
    Surjective (T.presentation formsS) := by
  apply Homology.cover_surjective
  intro x hx
  apply T.high_detect hp
  intro y
  rw [mul_comm]
  exact sep _ (fun i => hx i y)

def tests (v : I → T.R) : Prop :=
  (∀ s, ∑ i, formsS i ((T.asLayers (v i)).1 • s) = 0) ∧
  (∀ b, ∑ i, formsS i (T.qb (T.asLayers (v i)).2.1 b) = 0) ∧
  (∀ p, ∑ i, formsS i (T.pp (T.asLayers (v i)).2.2.1 p) = 0) ∧
  (∀ q, ∑ i, formsS i (T.qb q (T.asLayers (v i)).2.2.2.1) = 0) ∧
  (∑ i, formsS i ((T.asLayers (v i)).2.2.2.2) = 0)

omit [DecidableEq I] in
theorem eval_tests (v : I → T.R) :
    (∀ x, ∑ i, T.forms formsS i (v i * x) = 0) ↔ T.tests formsS v := by
  constructor
  · intro h
    refine ⟨fun s => ?_,fun b => ?_,fun p => ?_,fun q => ?_,?_⟩
    · simpa [forms,high_mul,axis_apply] using h (T.axis 0 0 0 s)
    · simpa [forms,high_mul,axis_apply] using h (T.axis 0 0 b 0)
    · simpa [forms,high_mul,axis_apply] using h (T.axis 0 p 0 0)
    · simpa [forms,high_mul,axis_apply] using h (T.axis q 0 0 0)
    · change (∑ i, T.forms formsS i (v i)) = 0
      simpa only [mul_one] using h 1
  · rintro ⟨h0,h1,h2,h3,h4⟩ x
    simp only [forms,LinearMap.comp_apply,high_mul,map_add,Finset.sum_add_distrib,h0,h1,h2,h3]
    have hs := congrArg (fun a => (T.asLayers x).1 • a) h4
    simp only [Finset.smul_sum,smul_zero] at hs
    simp only [map_smul,hs,add_zero]

theorem mem_ker (v : I → T.R) :
    v ∈ LinearMap.ker (T.presentation formsS) ↔ T.tests formsS v :=
  (Homology.mem_ker_cover _ _).trans (T.eval_tests formsS v)

end Ext12.Table
