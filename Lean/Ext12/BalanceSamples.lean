module

public import Ext12.BalanceThird

/-!
# Extending the third-degree identity to independent block inputs

For each pair of basis vectors we restrict the multiplication arguments to
the tested image. The proof of the sample-rank bound uses a larger space than
the paper's bound. The extra dimension is harmless for the main example and
avoids counting constrained cubic forms.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

variable {k X U T P H J ι Q : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
  [AddCommGroup T] [Module k T] [AddCommGroup P] [Module k P]
  [AddCommGroup Q] [Module k Q]

/-- All products evaluated against the two fixed inputs. -/
def samples (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T) (v w : U) :
    (J → T) →ₗ[k] (J → H → P × P) where
  toFun q j i := (μ (q j) (u j i v), μ (q j) (u j i w))
  map_add' a b := by funext j i; simp
  map_smul' a b := by funext j i; simp

theorem samples_bound [Fintype J] [Fintype H] [Module.Finite k X]
    (p : T →ₗ[k] X) (s : X →ₗ[k] T) (hs : ∀ a, p (s a) = a)
    (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (D : Submodule k P) [Module.Finite k D]
    (hD : ∀ a b, p a = 0 → μ a b ∈ D) (v w : U) :
    finrank k (LinearMap.range (samples μ u v w)) ≤
      Fintype.card J * finrank k X +
      Fintype.card J * (Fintype.card H * (finrank k D + finrank k D)) := by
  let f := samples μ u v w
  let h : (J → H → D × D) →ₗ[k] (J → H → P × P) :=
    ((D.subtype.prodMap D.subtype).compLeft H).compLeft J
  let ev := (f.comp (s.compLeft J)).coprod h
  have hle : LinearMap.range f ≤ LinearMap.range ev := by
    rintro _ ⟨q, rfl⟩
    let z := q - (s.compLeft J) ((p.compLeft J) q)
    have hz (j : J) : p (z j) = 0 := by
      change p (q j - s (p (q j))) = 0
      rw [map_sub, hs, sub_self]
    let y : J → H → D × D := fun j i =>
      (⟨μ (z j) (u j i v), hD _ _ (hz j)⟩, ⟨μ (z j) (u j i w), hD _ _ (hz j)⟩)
    refine ⟨((p.compLeft J) q, y), ?_⟩
    change f ((s.compLeft J) ((p.compLeft J) q)) + f z = f q
    rw [← map_add, show (s.compLeft J) ((p.compLeft J) q) + z = q by
      exact add_sub_cancel _ _]
  have hle' := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev)
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_prod, f] using hle'

/-- Simple rank witness at the main example's sizes. -/
theorem samples_main [Fintype J] [Fintype H] [Module.Finite k X]
    (p : T →ₗ[k] X) (s : X →ₗ[k] T) (hs : ∀ a, p (s a) = a)
    (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (D : Submodule k P) [Module.Finite k D]
    (hD : ∀ a b, p a = 0 → μ a b ∈ D)
    (hJ : Fintype.card J = 63) (hH : Fintype.card H = 2)
    (hX : finrank k X = 64) (hP : finrank k D = 2080) (v w : U) :
    finrank k (LinearMap.range (samples μ u v w)) ≤ 528192 ∧
    finrank k (LinearMap.range (samples μ u v w)) < 579915 := by
  have hr := samples_bound p s hs μ u D hD v w
  rw [hJ, hH, hX, hP] at hr
  exact ⟨hr, hr.trans_lt (by decide)⟩

variable [Fintype J] [Fintype H]

/-- The left factorization of a functional, as a bilinear map in v,w. -/
def pairEval (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (L : J → H → U →ₗ[k] Dual k P) (q : J → T) : Form2 k U :=
  ∑ j, ∑ i, (L j i).flip.comp ((μ (q j)).comp (u j i))

theorem pairEval_apply (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (L : J → H → U →ₗ[k] Dual k P) (q : J → T) (v w : U) :
    pairEval μ u L q v w = ∑ j, ∑ i, L j i w (μ (q j) (u j i v)) := by
  simp only [pairEval, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.flip_apply]

theorem pairEval_single [DecidableEq J]
    (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (L : J → H → U →ₗ[k] Dual k P) (j : J) (q : T) (v w : U) :
    pairEval μ u L (Pi.single j q) v w = ∑ i, L j i w (μ q (u j i v)) := by
  rw [pairEval_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Separate the blocks, without assuming that Q maps onto all of T.
Only the sampled projections indexed by *basis pairs* need full image. -/
theorem third_separate (μ : T →ₗ[k] T →ₗ[k] P) (u : J → H → U →ₗ[k] T)
    (L R : J → H → U →ₗ[k] Dual k P) (η : Q →ₗ[k] (J → T)) (b : Basis ι k U)
    (hη : ∀ a c, LinearMap.range ((samples μ u (b a) (b c)).comp η) =
      LinearMap.range (samples μ u (b a) (b c)))
    (h : ∀ q v w, pairEval μ u L (η q) v w = pairEval μ u R (η q) w v) :
    ∀ j, thirdEq μ (u j) (L j) (R j) := by
  classical
  have hb (q : J → T) (a c : ι) :
      pairEval μ u L q (b a) (b c) = pairEval μ u R q (b c) (b a) := by
    have hi : samples μ u (b a) (b c) q ∈
        LinearMap.range ((samples μ u (b a) (b c)).comp η) := by
      rw [hη]
      exact ⟨q, rfl⟩
    obtain ⟨q', hq⟩ := hi
    have hq₁ (j i) : μ (η q' j) (u j i (b a)) = μ (q j) (u j i (b a)) :=
      congrArg Prod.fst (congrFun (congrFun hq j) i)
    have hq₂ (j i) : μ (η q' j) (u j i (b c)) = μ (q j) (u j i (b c)) :=
      congrArg Prod.snd (congrFun (congrFun hq j) i)
    simpa only [pairEval_apply, hq₁, hq₂] using h q' (b a) (b c)
  have ht (q : J → T) : pairEval μ u L q = (pairEval μ u R q).flip := by
    apply b.ext
    intro a
    apply b.ext
    exact hb q a
  intro j q v w
  rw [← pairEval_single μ u L j, ← pairEval_single μ u R j]
  rw [ht, LinearMap.flip_apply]

/-- Full third-degree estimate with the original, unseparated balance tests. -/
theorem third_bound_on_image [Nontrivial X] [Module.Finite k X]
    {S : Type*} [AddCommGroup S] [Module k S]
    {p : T →ₗ[k] X} {μ : T →ₗ[k] T →ₗ[k] P}
    (d : ThirdProbes p μ) (h2 : (2 : k) ≠ 0)
    (u : J → H → U →ₗ[k] T)
    (hx : ∀ j, Function.Surjective (LinearMap.pi (fun i => p.comp (u j i))))
    (L R : S →ₗ[k] (J → H → U →ₗ[k] Dual k P))
    (η : Q →ₗ[k] (J → T)) (b : Basis ι k U)
    (hη : ∀ a c, LinearMap.range ((samples μ u (b a) (b c)).comp η) =
      LinearMap.range (samples μ u (b a) (b c)))
    (h : ∀ s q v w, pairEval μ u (L s) (η q) v w = pairEval μ u (R s) (η q) w v)
    (hdet : ∀ s, (∀ q v w, pairEval μ u (L s) (η q) v w = 0) → s = 0) :
    finrank k S ≤ Fintype.card J * (Fintype.card H * (Fintype.card H *
      (finrank k X + (finrank k X + 2).choose 3))) := by
  apply third_bound d h2 u hx L R
  · intro s
    exact third_separate μ u (L s) (R s) η b hη (h s)
  intro s hz
  apply hdet
  intro q v w
  simp only [pairEval_apply, hz, Finset.sum_const_zero]

end Ext12.Balance
