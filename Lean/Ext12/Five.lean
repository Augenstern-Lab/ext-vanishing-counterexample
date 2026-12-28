module

public import Ext12.QuarticRank

/-! Independence of the four plane tensors at each of five distinct
labels. The argument works over the rationals for any five of the labels. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Five
open Columns Grid.Two Function

def t (p : Blocks) : ℚ := ↑(p.val+1 : ℕ)
def a (p : Blocks) (i : I) : ℚ := alpha p i
def e (j : Blocks) (h : Bool) (i : I) : ℚ := ell j h i

theorem pos (j : Blocks) : 0 < t j := by unfold t; positivity

theorem inj : Injective t := by
  intro i j h
  unfold t at h
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R:=ℚ) h))

def d (j p : Blocks) (h : Bool) : ℚ := ∑ i : I, a p i * e j h i

theorem d0 (j p : Blocks) : d j p false = t p - t j := by
  norm_num [d,t,a,e,I,Fin.sum_univ_succ,ell,alpha,slot]
  ring

theorem d1 (j p : Blocks) : d j p true = t p ^ 5 - t j ^ 5 := by
  norm_num [d,t,a,e,I,Fin.sum_univ_succ,ell,alpha,slot]
  ring

theorem self (j : Blocks) (h : Bool) : d j j h = 0 := by
  cases h <;> simp [d0,d1]

def det (j p q : Blocks) := d j p false * d j q true - d j p true * d j q false

theorem nonsingular {j p q : Blocks} (hp : p ≠ j) (hq : q ≠ j) (hpq : q ≠ p) :
    det j p q ≠ 0 := by
  have hj := pos j
  have hp' := pos p
  have hq' := pos q
  have he : det j p q = (t p - t j) * (t q - t j) * (t q - t p) *
      (t j ^ 3 + t p ^ 3 + t q ^ 3 + t j ^ 2 * t p + t j ^ 2 * t q +
       t p ^ 2 * t j + t p ^ 2 * t q + t q ^ 2 * t j + t q ^ 2 * t p + t j * t p * t q) := by
    simp only [det,d0,d1]; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (inj.ne hp))
    (sub_ne_zero.mpr (inj.ne hq))) (sub_ne_zero.mpr (inj.ne hpq))) (by positivity)

def cross (p q : Blocks) : I → ℚ :=
  ![t p * t q ^ 5 - t p ^ 5 * t q, t p ^ 5 - t q ^ 5, t q - t p]

theorem cross_eval (j p q : Blocks) : ∑ i : I, cross p q i * a j i = det j p q := by
  rw [det,d0,d0,d1,d1]
  norm_num [a,alpha,t,cross,I,Fin.sum_univ_succ]
  ring

theorem eliminate {j p q : Blocks} (hp : p ≠ j) (hq : q ≠ j) (hpq : q ≠ p)
    (v : Bool → ℚ) (h : ∑ i, d j p i * v i = 0) (g : ∑ i, d j q i * v i = 0) :
    ∀ i, v i = 0 := by
  simp only [Fintype.sum_bool] at h g
  intro i
  apply (mul_eq_zero.mp (show det j p q * v i = 0 from ?_)).resolve_left (nonsingular hp hq hpq)
  unfold det
  cases i
  · linear_combination d j q true * h - d j p true * g
  · linear_combination d j p false * g - d j q false * h

abbrev Co := I × I × I

def entry (j : Blocks) (h l : Bool) (r : Co) :=
  e j h r.1 * e j l r.2.1 * a j r.2.2

def probe (p q v w : Blocks) (r : Co) :=
  a p r.1 * a q r.2.1 * cross v w r.2.2

theorem probe_entry (p q v w j : Blocks) (h l : Bool) :
    ∑ r, probe p q v w r * entry j h l r =
      d j p h * d j q l * det j v w := by
  rw [← cross_eval, mul_comm (d j p h) (d j q l), mul_comm _ (∑ i : I, cross v w i * a j i)]
  simp only [d,probe,entry,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun z _ => ?_
  ring

variable {B : Type} [Fintype B]

def read (j p q : Blocks) (z : Bool → Bool → ℚ) :=
  ∑ h, d j p h * ∑ l, d j q l * z h l

theorem contraction (b : B → Blocks) (f : B → Bool → Bool → ℚ)
    (hz : ∀ r : Co, ∑ s, ∑ h, ∑ l, entry (b s) h l r * f s h l = 0)
    (p q v w : Blocks) :
    ∑ s, read (b s) p q (f s) * det (b s) v w = 0 := by
  have he : ∑ r : Co, probe p q v w r *
      (∑ s, ∑ h, ∑ l, entry (b s) h l r * f s h l) = 0 := by simp only [hz,mul_zero,Finset.sum_const_zero]
  rw [← he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Co))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ (α:=Co))]
  unfold read
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ (α:=Co))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [← mul_assoc,← Finset.sum_mul,probe_entry]
  ring

theorem isolate (b : B → Blocks) (f : B → Bool → Bool → ℚ)
    (hz : ∀ r : Co, ∑ s, ∑ h, ∑ l, entry (b s) h l r * f s h l = 0)
    (s : B) (p q v w : Blocks) (hv : v ≠ b s) (hw : w ≠ b s) (hvw : w ≠ v)
    (supp : ∀ t, t ≠ s → b t = p ∨ b t = q ∨ b t = v ∨ b t = w ∨ f t = 0) :
    read (b s) p q (f s) = 0 := by
  have hc := contraction b f hz p q v w
  rw [Finset.sum_eq_single s] at hc
  · exact (mul_eq_zero.mp hc).resolve_right (nonsingular hv hw hvw)
  · intro t _ h
    rcases supp t h with he|he|he|he|he <;> simp [he,read,det,self,mul_comm]
  · simp

theorem five (b : B → Blocks) (f : B → Bool → Bool → ℚ)
    (hz : ∀ r : Co, ∑ s, ∑ h, ∑ l, entry (b s) h l r * f s h l = 0)
    (s : B) (g : Fin 5 → Blocks) (hg : Injective g) (h0 : b s = g 0)
    (supp : ∀ t, t ≠ s → b t = g 1 ∨ b t = g 2 ∨ b t = g 3 ∨ b t = g 4 ∨ f t = 0) :
    ∀ h l, f s h l = 0 := by
  have hn (i : Fin 5) (hi : i ≠ 0) : g i ≠ b s := h0.symm ▸ hg.ne hi
  have hpq (p q : Fin 5) (hp : p = 1 ∨ p = 2) (hq : q = 3 ∨ q = 4) :
      read (b s) (g p) (g q) (f s) = 0 := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · apply isolate b f hz s _ _ (g 2) (g 4) (hn _ (by decide)) (hn _ (by decide)) (hg.ne (by decide))
      intro t ht; specialize supp t ht; tauto
    · apply isolate b f hz s _ _ (g 2) (g 3) (hn _ (by decide)) (hn _ (by decide)) (hg.ne (by decide))
      intro t ht; specialize supp t ht; tauto
    · apply isolate b f hz s _ _ (g 1) (g 4) (hn _ (by decide)) (hn _ (by decide)) (hg.ne (by decide))
      intro t ht; specialize supp t ht; tauto
    · apply isolate b f hz s _ _ (g 1) (g 3) (hn _ (by decide)) (hn _ (by decide)) (hg.ne (by decide))
      intro t ht; specialize supp t ht; tauto
  have hr (q : Fin 5) (hq : q = 3 ∨ q = 4) := eliminate
    (hn 1 (by decide)) (hn 2 (by decide)) (hg.ne (by decide))
    (fun h => ∑ l, d (b s) (g q) l * f s h l)
    (hpq 1 q (.inl rfl) hq) (hpq 2 q (.inr rfl) hq)
  intro h
  exact eliminate (hn 3 (by decide)) (hn 4 (by decide)) (hg.ne (by decide)) (f s h)
    (hr 3 (.inl rfl) h) (hr 4 (.inr rfl) h)

end Ext12.Explicit.Five
