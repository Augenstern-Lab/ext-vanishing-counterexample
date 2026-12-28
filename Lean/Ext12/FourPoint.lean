module

public import Ext12.Five

/-! Eight coordinates for the one-input trace quotient.
Any four distinct labels detect them. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.One
open Columns Function Five

abbrev Ix := {r : I × I // r ≠ (0,0)}
abbrev Code := Ix → ℚ
def eval (x : Code) (j : Blocks) (h : Bool) : ℚ :=
  ∑ r : Ix, x r * e j h r.val.1 * a j r.val.2
def mul (x : Code) (w : W ℚ) (i : I) :=
  ∑ r : Ix, x r * w r.val.1 * (if i = r.val.2 then (1:ℚ) else 0)
def dot (j : Blocks) (w : W ℚ) := ∑ i, a j i * w i

theorem ix_card : Fintype.card Ix = 8 := by decide +kernel

theorem dot_mul (x : Code) (j : Blocks) (w : W ℚ) :
    dot j (mul x w) = ∑ r : Ix, x r * w r.val.1 * a j r.val.2 := by
  simp only [dot,mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite,mul_comm]

theorem dot_vec (j : Blocks) (w : W ℚ) :
    dot j w = w 0 + t j * w 1 + t j ^ 5 * w 2 := by
  norm_num [dot,I,Fin.sum_univ_succ,t,a,Grid.Two.alpha]
  ring

theorem dot_cross (j p q : Blocks) : dot j (cross p q) = det j p q := by
  rw [dot,← cross_eval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem line_unique {p q : Blocks} (hpq : q ≠ p) (w : W ℚ)
    (hp : dot p w = 0) (hq : dot q w = 0) : ∃ c : ℚ, ∀ i, w i = c * cross p q i := by
  have hd := sub_ne_zero.mpr (inj.ne hpq)
  rw [dot_vec] at hp hq
  refine ⟨w 2 / (t q - t p),?_⟩
  intro i
  rw [div_mul_eq_mul_div,eq_div_iff hd]
  fin_cases i
  · change w 0 * (t q - t p) = w 2 * (t p * t q ^ 5 - t p ^ 5 * t q)
    linear_combination t q * hp - t p * hq
  · change w 1 * (t q - t p) = w 2 * (t p ^ 5 - t q ^ 5)
    linear_combination hq - hp
  · rfl

theorem triple_zero {p q j : Blocks} (hp : p ≠ j) (hq : q ≠ j) (hpq : q ≠ p)
    (w : W ℚ) (h₁ : dot p w = 0) (h₂ : dot q w = 0) (h₃ : dot j w = 0) : w = 0 := by
  obtain ⟨c,hc⟩ := line_unique hpq w h₁ h₂
  have he : c * det j p q = 0 := by
    rw [← dot_cross,← h₃]
    simp [dot,hc,Finset.mul_sum,mul_left_comm]
  have hz := (mul_eq_zero.mp he).resolve_right (nonsingular hp hq hpq)
  funext i
  simp [hc,hz]

def eig (x : Code) (j : Blocks) := dot j (mul x (unit ℚ 0))

theorem eigen (x : Code) (j : Blocks) (hz : ∀ h, eval x j h = 0) (w : W ℚ) :
    dot j (mul x w) = eig x j * dot j w := by
  have he (i : I) : w i = dot j w * unit ℚ 0 i + w 1 * e j false i + w 2 * e j true i := by
    rw [dot_vec]
    fin_cases i <;> norm_num [e,t,Grid.Two.ell,Grid.Two.alpha,slot,unit,Pi.single_apply,I]
    ring
  rw [eig,dot_mul,dot_mul]
  conv => rhs; rw [← add_zero (_ * _),← add_zero (_ + _)]
  have rest : w 1 * eval x j false = 0 := by rw [hz,mul_zero]
  have rest' : w 2 * eval x j true = 0 := by rw [hz,mul_zero]
  conv => rhs; arg 2; rw [← rest']
  conv => rhs; arg 1; arg 2; rw [← rest]
  unfold eval
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he i.val.1]
  ring

theorem eig_pair (x : Code) (p q j k : Blocks)
    (hp : p ≠ j) (hq : q ≠ j) (hpk : p ≠ k) (hqk : q ≠ k) (hpq : q ≠ p)
    (zp : ∀ h, eval x p h = 0) (zq : ∀ h, eval x q h = 0)
    (zj : ∀ h, eval x j h = 0) (zk : ∀ h, eval x k h = 0) :
    eig x j = eig x k := by
  let w := cross p q
  have h₁ : dot p (mul x w) = 0 := by rw [eigen x p zp,dot_cross]; simp [det,self]
  have h₂ : dot q (mul x w) = 0 := by rw [eigen x q zq,dot_cross]; simp [det,self]
  obtain ⟨c,hc⟩ := line_unique hpq _ h₁ h₂
  have ht (i : Blocks) (zi : ∀ h, eval x i h = 0) (hi : p ≠ i) (hi' : q ≠ i) :
      eig x i = c := by
    apply mul_right_cancel₀ (nonsingular hi hi' hpq)
    rw [← dot_cross,← eigen x i zi]
    change dot i (mul x w) = _
    simp [dot,hc,Finset.mul_sum,mul_left_comm]
  exact (ht j zj hp hq).trans (ht k zk hpk hqk).symm

theorem read (x : Code) (r : Ix) : mul x (unit ℚ r.val.1) r.val.2 = x r := by
  unfold mul
  rw [Fintype.sum_eq_single r]
  · simp [unit]
  · intro z hz
    by_cases h : z.val.1 = r.val.1
    · have h' : r.val.2 ≠ z.val.2 := fun he => hz (Subtype.ext (Prod.ext h he.symm))
      simp [h']
    · simp [unit,h]

theorem detect (x : Code) (g : Fin 4 → Blocks) (hi : Injective g)
    (h : ∀ i b, eval x (g i) b = 0) : x = 0 := by
  have h1 := eig_pair x (g 2) (g 3) (g 1) (g 0) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (h 2) (h 3) (h 1) (h 0)
  have h2 := eig_pair x (g 1) (g 3) (g 2) (g 0) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (h 1) (h 3) (h 2) (h 0)
  have he (w : W ℚ) : mul x w = eig x (g 0) • w := by
    have hz (i : Fin 4) (hi' : eig x (g i) = eig x (g 0)) :
        dot (g i) (mul x w - eig x (g 0) • w) = 0 := by
      rw [← sub_eq_zero] at hi'
      have e : dot (g i) (mul x w - eig x (g 0) • w) =
          dot (g i) (mul x w) - eig x (g 0) * dot (g i) w := by
        simp [dot,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm]
      rw [e,eigen _ _ (h i),← sub_mul,hi',zero_mul]
    exact sub_eq_zero.mp (triple_zero (hi.ne (by decide)) (hi.ne (by decide))
      (hi.ne (by decide)) _ (hz 1 h1) (hz 2 h2) (hz 0 rfl))
  have he0 : mul x (unit ℚ 0) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    by_cases h0 : r.val.1 = 0
    · have h' : (0:I) ≠ r.val.2 := fun hh => r.property (Prod.ext h0 hh.symm)
      simp [h']
    · simp [unit,h0]
  rw [he] at he0
  have hc : eig x (g 0) = 0 := by simpa [unit] using he0
  funext r
  rw [← read x r,he,hc,zero_smul,Pi.zero_apply]; rfl

end Ext12.Explicit.One
