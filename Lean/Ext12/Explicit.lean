module

public import Ext12.Criterion
public import Mathlib.Data.Multiset.Sort

/-! The explicit rational table. All positions are zero-based, including
block positions in the coefficient array. The covector labels start at 1.
Large powers are terms in ℚ and need not be normalized. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Module LinearMap

abbrev Blocks := Fin 63
abbrev Vars := Fin 64
abbrev Cols := Fin 1323
abbrev Extras := Fin 579915
abbrev U (k : Type) := Cols → k
abbrev Y (k : Type) := Extras → k

def triples (s : ℕ) := s * (s - 1) * (s - 2) / 6

def cubicIndex (a b c : Vars) : ℕ :=
  let u := a.val
  let v := b.val
  let w := c.val
  64 + triples 66 - triples (64 - u + 2) + (v-u) * (129-u-v) / 2 + (w-v)

def pos : Incidence.Atom Vars → ℕ
  | .inl i => i.val
  | .inr t =>
    let l := t.toMultiset.sort (· ≤ ·)
    have h : l.length = 3 := (Multiset.length_sort ..).trans t.property
    cubicIndex l[0] l[1] l[2]

def nu := 2 * 1323 * 2886912
def ny := 579915 * 2886912

def idxU (j : Blocks) (v : Cols) (h : Bool) (r : Incidence.Atom Vars) :=
  (j.val * 1323 * 2 + v.val * 2 + h.toNat) * 45824 + pos r

def idxY (j : Blocks) (v : Extras) (r : Incidence.Atom Vars) :=
  nu + (j.val * 579915 + v.val) * 45824 + pos r

def idxXi (v w : Cols) (y : Extras) (i j r : I) :=
  nu + ny + ((v.val * 1323 + w.val) * 579915 + y.val) * 27 + r.val * 9 + i.val * 3 + j.val

variable {k V B : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype B]

def extend (f : B → V) : (B → k) →ₗ[k] V where
  toFun x := ∑ i, x i • f i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]

theorem extend_unit [DecidableEq B] (f : B → V) (i : B) :
    extend (k:=k) f (Pi.single i 1) = f i := by
  simp [extend,Pi.single_apply,ite_smul]

def params (x : ℕ → k) : Data k Blocks Vars (U k) (Y k) where
  a j := (j.val + 1 : ℕ)
  b j := ((j.val + 1 : ℕ) : k) ^ 5
  u j h := extend fun v r => x (idxU j v h r)
  eta j := extend fun y r => x (idxY j y r)

def coefficients (x : ℕ → k) : Pairing.Coeff k (U k) (Y k) :=
  extend fun v => extend fun w => extend fun y =>
    ∑ i : I, ∑ j : I, ∑ r : I, x (idxXi v w y i j r) •
      ((LinearMap.proj r : Dual k (W k)).comp
        ((LinearMap.proj j : (I → W k) →ₗ[k] W k).comp
          (LinearMap.proj i : Trace.Raw k →ₗ[k] (I → W k))))

theorem input_entry (x : ℕ → k) (j : Blocks) (h : Bool) (v : Cols) (r : Incidence.Atom Vars) :
    (params x).u j h (Pi.single v 1) r = x (idxU j v h r) := by
  simp only [params,extend_unit]

theorem extra_entry (x : ℕ → k) (j : Blocks) (v : Extras) (r : Incidence.Atom Vars) :
    (params x).eta j (Pi.single v 1) r = x (idxY j v r) := by
  simp only [params,extend_unit]

theorem xi_entry (x : ℕ → k) (v w : Cols) (y : Extras) (i j r : I) :
    coefficients x (Pi.single v 1) (Pi.single w 1) (Pi.single y 1)
      (Pairing.cell k i j (unit k r)) = x (idxXi v w y i j r) := by
  simp only [coefficients,extend_unit]
  simp [LinearMap.sum_apply,Pairing.cell_at,unit,Pi.single_apply,mul_ite]

def M : ℕ := 2596297 ^ 4
def powers (i : ℕ) : ℚ := ((10:ℚ) ^ (80*M)) ^ ((2*M+1)^i)
def D := params powers
def A := Pairing.fromCoefficients (coefficients powers)
abbrev R := (D.tbl A).R

theorem u_dim : finrank k (U k) = 1323 := by rw [finrank_pi,Fintype.card_fin]
theorem y_dim : finrank k (Y k) = 579915 := by rw [finrank_pi,Fintype.card_fin]

theorem model : IsLocalRing R ∧ FiniteDimensional ℚ R ∧ finrank ℚ R = 2596297 ∧
    finrank ℚ (D.tbl A).socle = 3 ∧ ¬ Module.Injective R R :=
  ⟨inferInstance,inferInstance,D.size A u_dim y_dim (Fintype.card_fin _) (Fintype.card_fin _),
    D.type_three A,D.nonGorenstein A⟩

theorem target : (D.Vanishes A 1 ∧ D.Vanishes A 2) ↔
    Function.Bijective ((D.piR A).restrictScalars ℚ) := D.criterion A

theorem target_dimension : finrank ℚ (D.Jt A) = 13297998 :=
  D.intersection_dimension A u_dim y_dim (Fintype.card_fin _) (Fintype.card_fin _)

end Ext12.Explicit
