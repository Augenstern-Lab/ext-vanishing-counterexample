module

public import Ext12.BalanceThirdLocal
public import Mathlib.Data.Sym.Card

/-! # Counting independent symmetric trilinear coefficients -/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

variable {k X ι : Type*} [Field k] [AddCommGroup X] [Module k X]

theorem triple_exists (s : Sym ι 3) :
    ∃ t : ι × ι × ι, s = t.1 ::ₛ t.2.1 ::ₛ t.2.2 ::ₛ Sym.nil := by
  obtain ⟨a, s', rfl⟩ := Sym.exists_eq_cons_of_succ s
  obtain ⟨b, s'', rfl⟩ := Sym.exists_eq_cons_of_succ s'
  obtain ⟨c, z, rfl⟩ := Sym.exists_eq_cons_of_succ s''
  rw [Sym.eq_nil_of_card_zero z]
  exact ⟨(a,b,c), rfl⟩

theorem symmetric_pair_value {F : Form3 k X} (hf : symmetric3 F)
    (e : ι → X) (v : X) {a b x y : ι}
    (h : a ::ₛ b ::ₛ Sym.nil = x ::ₛ y ::ₛ Sym.nil) :
    F v (e a) (e b) = F v (e x) (e y) := by
  have hm : a ∈ x ::ₛ y ::ₛ Sym.nil := h ▸ Sym.mem_cons_self _ _
  simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp only [Sym.cons_inj_right, Sym.cons_inj_left] at h
    rw [h]
  · rw [Sym.cons_swap x a] at h
    simp only [Sym.cons_inj_right, Sym.cons_inj_left] at h
    rw [h]
    exact hf.1 v _ _

theorem symmetric_triple_value {F : Form3 k X} (hf : symmetric3 F)
    (e : ι → X) {a b c x y z : ι}
    (h : a ::ₛ b ::ₛ c ::ₛ Sym.nil = x ::ₛ y ::ₛ z ::ₛ Sym.nil) :
    F (e a) (e b) (e c) = F (e x) (e y) (e z) := by
  have hm : a ∈ x ::ₛ y ::ₛ z ::ₛ Sym.nil := h ▸ Sym.mem_cons_self _ _
  simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · rw [Sym.cons_inj_right] at h
    exact symmetric_pair_value hf e _ h
  · rw [Sym.cons_swap x a, Sym.cons_inj_right] at h
    exact (symmetric_pair_value hf e _ h).trans (hf.2 _ _ _)
  · rw [Sym.cons_swap y a, Sym.cons_swap x a, Sym.cons_inj_right] at h
    exact (symmetric_pair_value hf e _ h).trans ((hf.2 _ _ _).trans (hf.1 _ _ _))

/-- Choose one ordering of each basis triple. The map is linear even on
nonsymmetric inputs. -/
def tripleCode (e : Basis ι k X) : Form3 k X →ₗ[k] (Sym ι 3 → k) where
  toFun F s :=
    let t := (triple_exists s).choose
    F (e t.1) (e t.2.1) (e t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tripleCode_apply (e : Basis ι k X) {F : Form3 k X} (hf : symmetric3 F)
    (a b c : ι) :
    tripleCode e F (a ::ₛ b ::ₛ c ::ₛ Sym.nil) = F (e a) (e b) (e c) :=
  (symmetric_triple_value hf e (triple_exists (a ::ₛ b ::ₛ c ::ₛ Sym.nil)).choose_spec).symm

theorem tripleCode_zero (e : Basis ι k X) {F : Form3 k X} (hf : symmetric3 F)
    (h : tripleCode e F = 0) : F = 0 := by
  apply e.ext
  intro a
  apply e.ext
  intro b
  apply e.ext
  intro c
  rw [← tripleCode_apply e hf a b c, h]
  rfl

theorem tripleCode_finrank (k ι : Type*) [Field k] [Fintype ι] :
    finrank k (Sym ι 3 → k) = (Fintype.card ι + 2).choose 3 := by
  classical
  rw [Module.finrank_pi, Sym.card_sym_eq_choose]
  rfl

end Ext12.Balance
