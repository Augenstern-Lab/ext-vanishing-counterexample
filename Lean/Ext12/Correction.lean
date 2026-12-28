module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Abel

/-! Flip-invariant cubic corrections, over the original field.
The two eigenspace maps can be prescribed separately. -/

@[expose] public section
noncomputable section
open LinearMap Module Function

namespace Ext12.Correction

variable {k V W X Y : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

def plus (s : V →ₗ[k] V) : Submodule k V := ker (s - LinearMap.id)
def minus (s : V →ₗ[k] V) : Submodule k V := ker (s + LinearMap.id)

@[simp] theorem onPlus (s : V →ₗ[k] V) (x : plus s) : s x = x := by
  exact sub_eq_zero.mp (show s x - (x : V) = 0 from x.property)

@[simp] theorem onMinus (s : V →ₗ[k] V) (x : minus s) : s x = -(x : V) := by
  exact eq_neg_of_add_eq_zero_left (show s x + (x : V) = 0 from x.property)

def join (s : V →ₗ[k] V) : (plus s × minus s) →ₗ[k] V :=
  (plus s).subtype.coprod (minus s).subtype

@[simp] theorem join_apply (s : V →ₗ[k] V) (x : plus s × minus s) :
    join s x = (x.1 : V) + (x.2 : V) := rfl

theorem join_bijective (s : V →ₗ[k] V) (hs : Involutive s) (h2 : (2 : k) ≠ 0) :
    Bijective (join s) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    rintro ⟨u,v⟩ h
    change (u : V) + (v : V) = 0 at h
    have h' := congrArg s h
    rw [map_add, onPlus, onMinus, map_zero] at h'
    have hu : (u : V) = 0 := by
      exact (smul_eq_zero.mp (show (2 : k) • (u : V) = 0 by
        rw [two_smul]
        calc
          _ = ((u : V) + (v : V)) + ((u : V) + -(v : V)) := by abel
          _ = 0 := by rw [h,h',zero_add])).resolve_left h2
    rw [hu,zero_add] at h
    exact Prod.ext (Subtype.ext hu) (Subtype.ext h)
  · intro z
    let y := (2 : k)⁻¹ • z
    have hp : y + s y ∈ plus s := by
      change s (y + s y) - (y + s y) = 0
      rw [map_add, hs y, add_comm (s y), sub_self]
    have hm : y - s y ∈ minus s := by
      change s (y - s y) + (y - s y) = 0
      rw [map_sub, hs y]
      abel
    refine ⟨(⟨_,hp⟩,⟨_,hm⟩), ?_⟩
    change (y + s y) + (y - s y) = z
    calc
      _ = (2 : k) • y := by rw [two_smul]; abel
      _ = z := smul_inv_smul₀ h2 z

def decompose (s : V →ₗ[k] V) (hs : Involutive s) (h2 : (2 : k) ≠ 0) :
    (plus s × minus s) ≃ₗ[k] V :=
  LinearEquiv.ofBijective (join s) (join_bijective s hs h2)

theorem decompose_swap (s : V →ₗ[k] V) (hs : Involutive s) (h2 : (2 : k) ≠ 0)
    (z : plus s × minus s) :
    s (decompose s hs h2 z) = decompose s hs h2 (z.1, -z.2) := by
  change s ((z.1 : V) + (z.2 : V)) = (z.1 : V) + -(z.2 : V)
  rw [map_add, onPlus, onMinus]

theorem equivariant_equiv (s : V →ₗ[k] V) (t : W →ₗ[k] W)
    (hs : Involutive s) (ht : Involutive t) (h2 : (2 : k) ≠ 0)
    (ep : plus s ≃ₗ[k] plus t) (em : minus s ≃ₗ[k] minus t) :
    ∃ e : V ≃ₗ[k] W, (∀ v, e (s v) = t (e v)) ∧
      ∀ (u : plus s) (v : minus s), e ((u : V) + (v : V)) = (ep u : W) + (em v : W) := by
  let a := decompose s hs h2
  let b := decompose t ht h2
  let e := (a.symm.trans (ep.prodCongr em)).trans b
  have spec (z : plus s × minus s) : e (a z) = b (ep z.1, em z.2) := by
    simp [e]
  refine ⟨e, ?_, fun u v => spec (u,v)⟩
  intro x
  obtain ⟨z,rfl⟩ := a.surjective x
  rw [show s (a z) = a (z.1,-z.2) from decompose_swap s hs h2 z, spec, spec,
    show t (b (ep z.1, em z.2)) = b (ep z.1, -(em z.2)) from
      decompose_swap t ht h2 (ep z.1,em z.2)]
  simp

/-- Lift any equivariant map from a subrepresentation to a quotient. -/
theorem lift_invariant
    (s : V →ₗ[k] V) (t : W →ₗ[k] W) (sx : X →ₗ[k] X) (ty : Y →ₗ[k] Y)
    (sx2 : Involutive sx) (ty2 : Involutive ty) (h2 : (2 : k) ≠ 0)
    (i : V →ₗ[k] X) (hi : Injective i) (p : Y →ₗ[k] W) (hp : Surjective p)
    (si : ∀ v, sx (i v) = i (s v)) (pt : ∀ y, p (ty y) = t (p y))
    (d : V →ₗ[k] W) (hd : ∀ v, d (s v) = t (d v)) :
    ∃ a : X →ₗ[k] Y, (∀ x, a (sx x) = ty (a x)) ∧ ∀ v, p (a (i v)) = d v := by
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨j,hj⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let g := j.comp (d.comp r)
  have hg (v : V) : p (g (i v)) = d v := by
    change (p.comp j) (d ((r.comp i) v)) = d v
    rw [hr,hj]
    rfl
  refine ⟨(2 : k)⁻¹ • (g + ty.comp (g.comp sx)), ?_, ?_⟩
  · intro x
    change (2 : k)⁻¹ • (g (sx x) + ty (g (sx (sx x)))) =
      ty ((2 : k)⁻¹ • (g x + ty (g (sx x))))
    rw [sx2, map_smul, map_add, ty2, add_comm]
  · intro v
    have ht (w : W) : t (t w) = w := by
      obtain ⟨y,rfl⟩ := hp w
      rw [← pt, ← pt, ty2]
    change p ((2 : k)⁻¹ • (g (i v) + ty (g (sx (i v))))) = d v
    rw [map_smul, map_add, si, pt, hg, hg, hd, ht, ← two_smul k, inv_smul_smul₀ h2]


/-- The trace-quotient pairing extension used in the construction.
Only an injection of the dual obstruction space into the space of available
tests is needed. No choice of complement preserved by the flip is assumed. -/
theorem extend_pairing
    (s : V →ₗ[k] V) (t : W →ₗ[k] W) (sx : X →ₗ[k] X) (ty : Y →ₗ[k] Y)
    (sx2 : Involutive sx) (ty2 : Involutive ty) (h2 : (2 : k) ≠ 0)
    (i : V →ₗ[k] X) (hi : Injective i) (j : Dual k W →ₗ[k] Y) (hj : Injective j)
    (si : ∀ v, sx (i v) = i (s v)) (tj : ∀ f, ty (j f) = j (t.dualMap f))
    (d : V →ₗ[k] W) (hd : ∀ v, d (s v) = t (d v)) :
    ∃ a : X →ₗ[k] Dual k Y, (∀ x y, a (sx x) (ty y) = a x y) ∧
      ∀ v f, a (i v) (j f) = f (d v) := by
  have hdual : Involutive ty.dualMap := by
    intro f
    ext y
    exact congrArg f (ty2 y)
  have he (v : V) :
      ((Dual.eval k W).comp d) (s v) = t.dualMap.dualMap (((Dual.eval k W).comp d) v) := by
    ext f
    exact congrArg f (hd v)
  have hj' (g : Dual k Y) :
      j.dualMap (ty.dualMap g) = t.dualMap.dualMap (j.dualMap g) := by
    ext f
    exact congrArg g (tj f)
  obtain ⟨a, ha, hres⟩ := lift_invariant s t.dualMap.dualMap sx ty.dualMap sx2 hdual
    h2 i hi j.dualMap (dualMap_surjective_of_injective hj) si hj' _ he
  refine ⟨a, ?_, ?_⟩
  · intro x y
    rw [ha, dualMap_apply, ty2]
  · intro v f
    exact LinearMap.congr_fun (hres v) f

/-- In particular, equality of the two separate sign dimensions suffices
for a perfect restricted pairing. -/
theorem perfect_correction [FiniteDimensional k V] [FiniteDimensional k W]
    (s : V →ₗ[k] V) (t : W →ₗ[k] W) (sx : X →ₗ[k] X) (ty : Y →ₗ[k] Y)
    (hs : Involutive s) (ht : Involutive t)
    (sx2 : Involutive sx) (ty2 : Involutive ty) (h2 : (2 : k) ≠ 0)
    (i : V →ₗ[k] X) (hi : Injective i) (j : Dual k W →ₗ[k] Y) (hj : Injective j)
    (si : ∀ v, sx (i v) = i (s v)) (tj : ∀ f, ty (j f) = j (t.dualMap f))
    (hp : finrank k (plus s) = finrank k (plus t))
    (hm : finrank k (minus s) = finrank k (minus t)) :
    ∃ (a : X →ₗ[k] Dual k Y) (e : V ≃ₗ[k] W),
      (∀ x y, a (sx x) (ty y) = a x y) ∧ ∀ v f, a (i v) (j f) = f (e v) := by
  obtain ⟨e, he, _⟩ := equivariant_equiv s t hs ht h2 (LinearEquiv.ofFinrankEq _ _ hp)
    (LinearEquiv.ofFinrankEq _ _ hm)
  obtain ⟨a,ha,hres⟩ := extend_pairing s t sx ty sx2 ty2 h2 i hi j hj si tj e.toLinearMap he
  exact ⟨a,e,ha,hres⟩

end Ext12.Correction
