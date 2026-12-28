module

public import Ext12.Minors
public import Ext12.Indexing
public import Mathlib.RingTheory.Localization.FractionRing

/-! Polynomial matrices for the ordered products. The two types of entries
are handled separately before specializing the 63-block matrix. -/
@[expose] public noncomputable section
namespace Ext12.Digits
open MvPolynomial

def Good (p : Poly) (n : ℕ) := p.totalDegree ≤ 2 ∧ mass p ≤ n

theorem var_mass (i : ℕ) : mass (X i) = 1 := by
  exact mass_mono (Finsupp.single i 1) 1

theorem term (i j : ℕ) : Good (X i * X j) 1 := by
  constructor
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (mass_mul _ _).trans (by simp [var_mass])

theorem blank : Good 0 1 := by simp [Good,mass]

theorem good_add {p q : Poly} {a b : ℕ} (hp : Good p a) (hq : Good q b) :
    Good (p+q) (a+b) :=
  ⟨(totalDegree_add _ _).trans (max_le hp.1 hq.1),(mass_add _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem good_sum {I : Type} [Fintype I] {p : I → Poly} {a : ℕ} (h : ∀ i, Good (p i) a) :
    Good (∑ i, p i) (Fintype.card I * a) := by
  refine ⟨totalDegree_finsetSum_le (fun i _ => (h i).1),(mass_sum _ _).trans ?_⟩
  simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => mass (p i))
    (g:=fun _ => a) (fun i _ => (h i).2)

end Ext12.Digits
namespace Ext12.Explicit
open Digits Incidence MvPolynomial Function
open scoped Sym

abbrev Inp := Input Blocks Vars
abbrev Out := Output Blocks Vars

def index (v : Cols) (a : Inp) := idxU a.1 v a.2.1 a.2.2

theorem pos_lt (a : Atom Vars) : pos a < 45824 := by
  cases a with
  | inl i => exact i.isLt.trans (by decide)
  | inr t => exact (right_index t).2

theorem index_distinct : Injective (uncurry index) := by
  rintro ⟨v,j,h,a⟩ ⟨w,l,t,b⟩ he
  have ha := pos_lt a
  have hb := pos_lt b
  change idxU j v h a = idxU l w t b at he
  unfold idxU at he
  have he' : pos a = pos b := by omega
  have e := pos_injective he'
  subst b
  have hu : h.toNat < 2 := by cases h <;> decide
  have ht : t.toNat < 2 := by cases t <;> decide
  have eqv : v.val = w.val := by omega
  have eqj : j.val = l.val := by omega
  have eqb : h.toNat = t.toNat := by omega
  have eqh : h = t := by cases h <;> cases t <;> simp_all
  exact Prod.ext (Fin.ext eqv) (Prod.ext (Fin.ext eqj) (Prod.ext eqh rfl))

def prodMat : Matrix Out (Cols × Cols) Poly :=
  Matrix.of fun o v =>
    let ⟨a,h,l,b,p⟩ := o
    if b then
      (∑ i : Vars, X (index v.1 (a,h,.inl i)) * X (index v.2 (a,l,.inr (i ::ₛ p)))) +
      (∑ i : Vars, X (index v.2 (a,l,.inl i)) * X (index v.1 (a,h,.inr (i ::ₛ p))))
    else
      ∑ i : Vars, ∑ j : Vars, if pair i j = p then
        X (index v.1 (a,h,.inl i)) * X (index v.2 (a,l,.inl j)) else 0

theorem bounds (o : Out) (v : Cols × Cols) : Good (prodMat o v) (10^41) := by
  obtain ⟨a,h,l,b,p⟩ := o
  suffices ∃ n, n ≤ 10^41 ∧ Good (prodMat (a,h,l,b,p) v) n by
    obtain ⟨n,hn,h⟩ := this
    exact ⟨h.1,h.2.trans hn⟩
  cases b
  · refine ⟨Fintype.card Vars * (Fintype.card Vars * 1),by rw [Fintype.card_fin]; decide,?_⟩
    simp only [prodMat,Matrix.of_apply,Bool.false_eq_true,ite_false]
    refine good_sum fun i => good_sum fun j => ?_
    split
    · exact term _ _
    · exact blank
  · refine ⟨Fintype.card Vars * 1 + Fintype.card Vars * 1,by rw [Fintype.card_fin]; decide,?_⟩
    simp only [prodMat,Matrix.of_apply,ite_true]
    exact good_add (good_sum fun _ => term _ _) (good_sum fun _ => term _ _)

variable {K : Type} [Field K]

def sample (f : Poly →+* K) (v : Cols) (a : Inp) := f (X (index v a))

theorem col_formula (f : Poly →+* K) (v : Cols × Cols) :
    (prodMat.map f).col v = quadratic (sample f v.1) (sample f v.2) := by
  funext o
  obtain ⟨a,h,l,b,p⟩ := o
  change f (prodMat (a,h,l,b,p) v) = _
  cases b
  · rw [quadratic_pure]
    simp [prodMat,product,linPart,sample,map_sum,Finset.mul_sum,apply_ite]
  · rw [quadratic_mixed]
    simp [prodMat,contract,linPart,cubPart,sample,map_sum]

end Ext12.Explicit
