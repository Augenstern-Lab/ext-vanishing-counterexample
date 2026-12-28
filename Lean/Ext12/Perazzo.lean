module

public import Ext12.Blocks
public import Ext12.IncidenceCoordinates
public import Mathlib.Tactic.Abel

/-! The hyperbolic Perazzo block in the unordered monomial coordinates
used by the quadratic incidence argument. -/

@[expose] public noncomputable section
namespace Ext12.Perazzo
open Module LinearMap Incidence

abbrev T (k S : Type*) := Atom S → k
abbrev P (k S : Type*) := Bool × Sym S 2 → k

variable {k S : Type*} [Field k] [Fintype S] [DecidableEq S]

def lin (x : T k S) (i : S) := x (.inl i)
def cub (x : T k S) (t : Sym S 3) := x (.inr t)

def muFun (x y : T k S) : P k S := fun p => match p.1 with
  | false => product (lin x) (lin y) p.2
  | true => contract (cub y) (lin x) p.2 + contract (cub x) (lin y) p.2

theorem product_sym (u v : S → k) (p : Sym S 2) : product u v p = product v u p := by
  simp only [product,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [pair_comm i j,mul_comm]

theorem mu_sym (x y : T k S) : muFun x y = muFun y x := by
  funext ⟨b,p⟩
  cases b
  · exact product_sym _ _ _
  · exact add_comm _ _

theorem mu_add (x y z : T k S) : muFun (x+y) z = muFun x z + muFun y z := by
  funext ⟨b,p⟩
  cases b <;> simp [muFun,lin,cub,product,contract,add_mul,mul_add,Finset.sum_add_distrib]
  abel

theorem mu_smul (c : k) (x y : T k S) : muFun (c • x) y = c • muFun x y := by
  funext ⟨b,p⟩
  cases b <;> simp [muFun,lin,cub,product,contract,mul_add,Finset.mul_sum,mul_assoc,mul_left_comm]

def mu : T k S →ₗ[k] T k S →ₗ[k] P k S :=
  LinearMap.mk₂ k muFun mu_add mu_smul
    (by intro x y z; rw [mu_sym, mu_add,mu_sym y x,mu_sym z x])
    (by intro c x y; rw [mu_sym,mu_smul,mu_sym y x])

def hypFun (x y : P k S) : k :=
  (∑ p, x (false,p) * y (true,p)) + ∑ p, y (false,p) * x (true,p)

theorem hyp_sym (x y : P k S) : hypFun x y = hypFun y x := add_comm _ _

def hyp : P k S →ₗ[k] Dual k (P k S) :=
  LinearMap.mk₂ k hypFun
    (by intros; simp [hypFun,add_mul,mul_add,Finset.sum_add_distrib]; abel)
    (by intros; simp [hypFun,Finset.mul_sum,mul_add,mul_assoc,mul_left_comm])
    (by intros; simp [hypFun,add_mul,mul_add,Finset.sum_add_distrib]; abel)
    (by intros; simp [hypFun,Finset.mul_sum,mul_add,mul_assoc,mul_left_comm])

theorem hyp_nonsingular (p : P k S) (h : ∀ r, hyp p r = 0) : p = 0 := by
  funext ⟨b,t⟩
  have f := h (Pi.single (!b,t) 1)
  cases b <;> simpa [hyp,hypFun,Pi.single_apply,mul_ite,ite_mul] using f

def polarTerm (x y z w : T k S) :=
  ∑ p, product (lin x) (lin y) p * contract (cub w) (lin z) p

theorem polar_comm (x y z w : T k S) : polarTerm x y z w = polarTerm y x z w := by
  exact Finset.sum_congr rfl fun p _ => by rw [product_sym]

theorem polar_formula (x y z w : T k S) :
    polarTerm x y z w = ∑ i, ∑ j, ∑ l, lin x i * (lin y j * (lin z l *
      cub w (l ::ₛ pair i j))) := by
  unfold polarTerm product
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite,ite_mul,contract,Finset.mul_sum,mul_assoc]

theorem polar_tail (x y z w : T k S) : polarTerm x y z w = polarTerm x z y w := by
  rw [polar_formula,polar_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  have he : l ::ₛ pair i j = j ::ₛ pair i l := by
    rw [pair_comm i j, pair_comm i l]
    exact Sym.cons_swap ..
  rw [he,mul_left_comm (lin y j)]

theorem polar_rotate (x y z w : T k S) :
    polarTerm x y z w = polarTerm y z x w := by
  rw [polar_comm, polar_tail y x z]

theorem hyp_mu (x y z w : T k S) :
    hyp (mu x y) (mu z w) = (polarTerm x y z w + polarTerm x y w z) +
      (polarTerm z w x y + polarTerm z w y x) := by
  simp [hyp,hypFun,mu,muFun,polarTerm,mul_add,Finset.sum_add_distrib]

theorem polar (x y z w : T k S) :
    hyp (mu x y) (mu z w) = hyp (mu y z) (mu x w) := by
  rw [hyp_mu,hyp_mu,polar_rotate x y z,polar_tail x y w,polar_rotate z w x,
    polar_comm w x z,polar_rotate z w y,polar_comm w y z,polar_tail y w z]
  abel

def block (k S : Type*) [Field k] [Fintype S] [DecidableEq S] :
    Block k (T k S) (P k S) :=
  ⟨mu,hyp,mu_sym,hyp_sym,hyp_nonsingular,polar⟩


theorem mu_radical (x : T k S) (hx : ∀ y, mu x y = 0) : x = 0 := by
  have diag (i j : S) (h : pair j i = pair i i) : j = i := by
    rw [pair_comm j i] at h
    exact (Sym.cons_inj_left j i (Sym.nil : Sym S 0)).mp ((Sym.cons_inj_right i _ _).mp h)
  have hl (i : S) : lin x i = 0 := by
    have f := congrFun (hx (Pi.single (.inl i) 1)) (false,pair i i)
    change product (lin x) (lin (Pi.single (.inl i) 1)) (pair i i) = 0 at f
    have e (j : S) : (∑ l : S, if pair j l = pair i i then
        lin (Pi.single (.inl i) (1:k)) l else 0) = if j = i then 1 else 0 := by
      rw [Fintype.sum_eq_single i]
      · by_cases hj : j = i
        · simp [hj,lin]
        · simp [hj,mt (diag i j) hj]
      · intro l hli
        simp [lin,hli]
    unfold product at f
    simpa [e,mul_ite] using f
  funext a
  cases a with
  | inl i => exact hl i
  | inr t =>
    obtain ⟨i,p,rfl⟩ := t.exists_eq_cons_of_succ
    have f := congrFun (hx (Pi.single (.inl i) 1)) (true,p)
    change contract (cub (Pi.single (.inl i) (1:k))) (lin x) p +
      contract (cub x) (lin (Pi.single (.inl i) 1)) p = 0 at f
    simpa [contract,lin,cub,Pi.single_apply,ite_mul] using f

variable {A : Type*} [Fintype A] [DecidableEq A]

def slot (x : Input A S → k) (a : A) (h : Bool) : T k S :=
  fun t => x (a,h,t)

theorem ordered_product (x y : Input A S → k) (a : A) (h l : Bool) (p : Bool × Sym S 2) :
    quadratic x y (a,h,l,p) = (block k S).mu (slot x a h) (slot y a l) p := by
  obtain ⟨b,p⟩ := p
  cases b
  · exact quadratic_pure x y a h l p
  · exact quadratic_mixed x y a h l p

theorem atom_dimension (h : Fintype.card S = 64) : finrank k (T k S) = 45824 := by
  rw [finrank_pi, Fintype.card_sum, Sym.card_sym_eq_choose,h]
  decide

theorem output_dimension (h : Fintype.card S = 64) : finrank k (P k S) = 4160 := by
  rw [finrank_pi,Fintype.card_prod,Fintype.card_bool,Sym.card_sym_eq_choose,h]
  decide

end Ext12.Perazzo
