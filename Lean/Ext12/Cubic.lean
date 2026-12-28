module

public import Ext12.Column

/-! From flip-invariant functionals on the trace quotient to an honest
symmetric cubic and the higher component of the product of two columns. -/

@[expose] public noncomputable section
namespace Ext12.Columns

open LinearMap Module
variable {k U Y T J : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
  [AddCommGroup T] [Module k T]

structure Pairing (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] where
  f : U →ₗ[k] U →ₗ[k] Y →ₗ[k] Dual k (Trace.Raw k)
  swap : ∀ x y z F, f x y z F = f y x z (Trace.flip k F)
  trace : ∀ x y z p, f x y z (Trace.insertTr k p) = 0

namespace Pairing

def cell (k : Type*) [Field k] (i j : I) : W k →ₗ[k] Trace.Raw k :=
  (LinearMap.single k (fun _ : I => I → W k) i).comp
    (LinearMap.single k (fun _ : I => W k) j)

theorem cell_at (i j a b c : I) (w : W k) :
    cell k i j w a b c = if a = i then (if b = j then w c else 0) else 0 := by
  change (Pi.single i (Pi.single j w) : Trace.Raw k) a b c = _
  simp [Pi.single_apply,ite_apply]

theorem cell_flip (i j : I) (w : W k) :
    Trace.flip k (cell k i j w) = cell k j i w := by
  funext a b c
  rw [Trace.flip_apply,cell_at,cell_at]
  split_ifs <;> rfl

theorem cell_trace (j : I) :
    ∑ i, cell k i j (unit k i) = Trace.insertTr k (unit k j,0) := by
  funext a b c
  simp [Finset.sum_apply,cell_at,Trace.insertTr,unit,Pi.single_apply]
  split_ifs <;> simp_all

variable (A : Pairing k U Y)

def part (x y z : Q U Y) (w : W k) : k :=
  ∑ i, ∑ j, A.f (x.1 i) (y.1 j) z.2 (cell k i j w)

theorem part_comm (x y z : Q U Y) (w : W k) :
    A.part x y z w = A.part y x z w := by
  unfold part
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [A.swap,cell_flip]

def tri (x y z : Q U Y) (w : W k) : k :=
  A.part x y z w + A.part y z x w + A.part z x y w

theorem tri_comm (x y z : Q U Y) (w : W k) :
    A.tri x y z w = A.tri y x z w := by
  unfold tri
  rw [A.part_comm y x, A.part_comm x z, A.part_comm z y]
  abel

theorem tri_cycle (x y z : Q U Y) (w : W k) :
    A.tri x y z w = A.tri y z x w := by unfold tri; abel

theorem tri_add (x u y z : Q U Y) (w : W k) :
    A.tri (x+u) y z w = A.tri x y z w + A.tri u y z w := by
  simp [tri,part,Finset.sum_add_distrib]
  abel

theorem tri_smul (c : k) (x y z : Q U Y) (w : W k) :
    A.tri (c • x) y z w = c * A.tri x y z w := by
  simp [tri,part,mul_add,Finset.mul_sum]

def evalLast (x y z : Q U Y) : Dual k (W k) where
  toFun := A.tri x y z
  map_add' a b := by simp [tri,part,Finset.sum_add_distrib]; abel
  map_smul' c w := by simp [tri,part,mul_add,Finset.mul_sum]

theorem part_col (u : U) (i : I) (y z : Q U Y) (w : W k) :
    A.part (col k Y i u) y z w = ∑ j, A.f u (y.1 j) z.2 (cell k i j w) := by
  unfold part
  rw [Fintype.sum_eq_single i]
  · simp [col]
  · intro l hl
    simp [col,hl]

theorem part_trace (u : U) (x y : Q U Y) :
    ∑ i, A.part (col k Y i u) x y (unit k i) = 0 := by
  simp_rw [part_col]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← map_sum,cell_trace,A.trace]

theorem tri_trace (u : U) (x y : Q U Y) :
    ∑ i, A.tri x y (col k Y i u) (unit k i) = 0 := by
  simp only [tri, Finset.sum_add_distrib, part_comm A y (col k Y _ u),part_trace,add_zero]
  simp [part,col]

theorem tri_col (u v : U) (i j : I) (z : Q U Y) (w : W k) :
    A.tri (col k Y i u) (col k Y j v) z w = A.f u v z.2 (cell k i j w) := by
  unfold tri
  rw [part_col]
  have h : ∀ (x y : Q U Y) (r : U) (l : I), A.part x y (col k Y l r) w = 0 := by
    intro x y r l
    simp [part,col]
  rw [h,h,add_zero,add_zero,Fintype.sum_eq_single j]
  · simp [col]
  · intro l hl
    simp [col,hl]

def raw (x y : Q U Y) : Dual k (Rows U Y) where
  toFun v := ∑ i, A.tri x y (v i) (unit k i)
  map_add' a b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, ← A.tri_cycle (a i + b i), tri_add, tri_cycle, tri_cycle A (b i)]
  map_smul' c v := by
    rw [RingHom.id_apply,smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, ← A.tri_cycle (c • v i), tri_smul, tri_cycle]

theorem rel (x y : Q U Y) : range (diag k U Y) ≤ ker (A.raw x y) := by
  rintro _ ⟨u,rfl⟩
  exact A.tri_trace u x y

def val (x y : Q U Y) : Dual k (C k U Y) :=
  (range (diag k U Y)).liftQ (A.raw x y) (A.rel x y)

theorem val_mk (x y : Q U Y) (v : Rows U Y) :
    A.val x y ((range (diag k U Y)).mkQ v) = ∑ i, A.tri x y (v i) (unit k i) := rfl

theorem val_symm (x y : Q U Y) : A.val x y = A.val y x := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (range (diag k U Y)).mkQ_surjective z
  rw [val_mk,val_mk]
  exact Finset.sum_congr rfl fun _ _ => A.tri_comm _ _ _ _

theorem val_add (x u y : Q U Y) : A.val (x+u) y = A.val x y + A.val u y := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (range (diag k U Y)).mkQ_surjective z
  simp only [val_mk,tri_add,Finset.sum_add_distrib,LinearMap.add_apply]

theorem val_smul (c : k) (x y : Q U Y) : A.val (c • x) y = c • A.val x y := by
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (range (diag k U Y)).mkQ_surjective z
  simp only [val_mk,tri_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem val_coord (x y z : Q U Y) (w : W k) :
    A.val x y (coord k U Y w z) = A.tri x y z w := by
  rw [coord_apply,val_mk]
  have e : ∑ i, w i • unit k i = w := by
    funext j
    simp [Finset.sum_apply,unit,Pi.single_apply,mul_ite]
  calc
    _ = (A.evalLast x y z) (∑ i, w i • unit k i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [outer_apply, ← A.tri_cycle (w i • z), tri_smul, tri_cycle, map_smul]
      rfl
    _ = _ := by rw [e]; rfl

def delta : Q U Y →ₗ[k] Q U Y →ₗ[k] Dual k (C k U Y) :=
  LinearMap.mk₂ k A.val A.val_add A.val_smul
    (by intro x y z; rw [val_symm, val_add, val_symm A y x, val_symm A z x])
    (by intro c x y; rw [val_symm, val_smul, val_symm A y x])

def cubic (D : Params k J T U Y) : Cubic D.frame where
  delta := A.delta
  symm := A.val_symm
  cyclic x y z w := by
    change A.val x y (coord k U Y w z) = A.val y z (coord k U Y w x)
    rw [val_coord,val_coord,tri_cycle]

theorem correction_entry (D : Params k J T U Y) (u v : U) (i j : I)
    (w : W k) (z : Q U Y) :
    (A.cubic D).delta (col k Y i u) (col k Y j v) (D.frame.a w z) =
      A.f u v z.2 (cell k i j w) :=
  (A.val_coord _ _ z w).trans (A.tri_col u v i j z w)

end Pairing
end Ext12.Columns
