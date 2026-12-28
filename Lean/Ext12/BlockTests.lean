module

public import Ext12.Perazzo
public import Ext12.BalanceThird
public import Ext12.BalanceFourth

/-! Coordinates for the degree-three and degree-four local probes.
No factorial conventions are imposed on symmetric powers. -/
@[expose] public noncomputable section
namespace Ext12.Perazzo
open Incidence Module LinearMap Balance

variable {k S : Type} [Field k] [Fintype S] [DecidableEq S]
abbrev X (k S : Type) := S → k

def projX (k S : Type) [Field k] : T k S →ₗ[k] X k S where
  toFun := lin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def injectX (k S : Type) [Field k] : X k S →ₗ[k] T k S where
  toFun x := Sum.elim x 0
  map_add' _ _ := by funext a; cases a <;> simp
  map_smul' _ _ := by funext a; cases a <;> simp

omit [Fintype S] [DecidableEq S] in
theorem proj_inj (v : X k S) : projX k S (injectX k S v) = v := rfl

def injectP (k S : Type) [Field k] : (Sym S 2 → k) →ₗ[k] P k S where
  toFun w p := if p.1 then w p.2 else 0
  map_add' a b := by funext ⟨h,p⟩; cases h <;> simp
  map_smul' a b := by funext ⟨h,p⟩; cases h <;> simp

omit [Fintype S] [DecidableEq S] in
theorem injectP_inj : Function.Injective (injectP k S) := by
  intro v w h
  exact funext fun p => congrFun h (true,p)

theorem image_size (hs : Fintype.card S = 64) :
    finrank k (range (injectP k S)) = 2080 := by
  rw [finrank_range_of_inj injectP_inj,finrank_pi,Sym.card_sym_eq_choose,hs]
  decide

theorem in_image (v w : T k S) (hv : projX k S v = 0) :
    mu v w ∈ range (injectP k S) := by
  refine ⟨fun p => mu v w (true,p),?_⟩
  funext ⟨b,p⟩
  cases b
  · change 0 = product (lin v) (lin w) p
    change lin v = 0 at hv
    simp [product,hv]
  · rfl

def word (φ : Dual k (X k S)) {n : ℕ} (w : Sym S n) : k :=
  (w.toMultiset.map fun i => φ (Pi.single i 1)).prod

omit [Fintype S] in
theorem word_cons (φ : Dual k (X k S)) {n : ℕ} (w : Sym S n) (i : S) :
    word φ (i ::ₛ w) = φ (Pi.single i 1) * word φ w := by
  change ((i ::ₘ w.toMultiset).map _).prod = _
  rw [Multiset.map_cons,Multiset.prod_cons]
  rfl

omit [Fintype S] in
theorem word_pair (φ : Dual k (X k S)) (i j : S) :
    word φ (pair i j) = φ (Pi.single i 1) * φ (Pi.single j 1) := by
  rw [pair,word_cons,word_cons]
  have he : word φ (Sym.nil : Sym S 0) = 1 := by
    change ((0 : Multiset S).map _).prod = _
    simp
  rw [he,mul_one]

omit [Fintype S] [DecidableEq S] in
theorem decomp (p : Sym S 2) : ∃ t : S × S, pair t.1 t.2 = p := by
    obtain ⟨i,v,rfl⟩ := p.exists_eq_cons_of_succ
    obtain ⟨j,t,rfl⟩ := v.exists_eq_cons_of_succ
    rw [Sym.eq_nil_of_card_zero t]
    exact ⟨(i,j),rfl⟩

def ordered (p : Sym S 2) : S × S := Classical.choose (decomp p)

omit [Fintype S] [DecidableEq S] in
theorem order_rule (p : Sym S 2) : pair (ordered p).1 (ordered p).2 = p := by
  exact Classical.choose_spec (decomp p)

def sq (k S : Type) [Field k] [DecidableEq S] :
    Dual k (X k S) →ₗ[k] Dual k (X k S) →ₗ[k] P k S :=
  LinearMap.mk₂ k (fun φ ψ => injectP k S fun p =>
    φ (Pi.single (ordered p).1 1) * ψ (Pi.single (ordered p).2 1))
    (by intros; funext ⟨b,p⟩; cases b <;> simp [injectP,add_mul])
    (by intros; funext ⟨b,p⟩; cases b <;> simp [injectP,mul_assoc])
    (by intros; funext ⟨b,p⟩; cases b <;> simp [injectP,mul_add])
    (by intros; funext ⟨b,p⟩; cases b <;> simp [injectP,mul_left_comm])

omit [Fintype S] in
theorem sq_eval (φ : Dual k (X k S)) (p : Sym S 2) :
    sq k S φ φ (true,p) = word φ p := by
  exact (word_pair φ (ordered p).1 (ordered p).2).symm.trans
    (congrArg (word φ) (order_rule p))

theorem dual_expand (φ : Dual k (X k S)) (x : X k S) :
    ∑ i, x i * φ (Pi.single i 1) = φ x := by
  have he : ∑ i, x i • (Pi.single i 1 : X k S) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg φ he

theorem pure_cube (φ : Dual k (X k S)) :
    ∃ q : T k S, ∀ a, mu q a = φ (projX k S a) • sq k S φ φ := by
  refine ⟨Sum.elim 0 (word φ),?_⟩
  intro a
  funext ⟨b,p⟩
  cases b
  · change product 0 (lin a) p = φ _ * 0
    simp [product]
  · change contract (cub a) 0 p + contract (word φ) (lin a) p =
      φ (lin a) * sq k S φ φ (true,p)
    simp [contract,word_cons,sq_eval,← mul_assoc,← Finset.sum_mul,dual_expand]

def probeSquare (φ : Dual k (X k S)) : Dual k (P k S) where
  toFun p := ∑ t, p (false,t) * word φ t
  map_add' _ _ := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_assoc]

theorem squares_test : squareTests (projX k S) mu := by
  intro φ
  refine ⟨probeSquare φ,fun a b => ?_⟩
  change ∑ t, product (lin a) (lin b) t * word φ t = φ (lin a) * φ (lin b)
  simp only [product,Finset.sum_mul]
  rw [Finset.sum_comm,← dual_expand φ (lin a),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm,← dual_expand φ (lin b),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite,ite_mul,word_pair]
  ring

def squareSpan (k S : Type) [Field k] [DecidableEq S] :=
  Submodule.span k (Set.range (fun φ => sq k S φ φ))

omit [Fintype S] in
theorem cross_in (φ ψ : Dual k (X k S)) :
    sq k S φ ψ + sq k S ψ φ ∈ squareSpan k S := by
  have hd (x) : sq k S x x ∈ squareSpan k S := Submodule.subset_span ⟨x,rfl⟩
  have h := (squareSpan k S).sub_mem
    ((squareSpan k S).sub_mem (hd (φ+ψ)) (hd φ)) (hd ψ)
  simp only [map_add,LinearMap.add_apply] at h
  convert h using 1
  abel

theorem square_in (h2 : (2:k) ≠ 0) (w : Sym S 2 → k) :
    injectP k S w ∈ squareSpan k S := by
  let δ (i : S) : Dual k (X k S) := LinearMap.proj i
  have hv : 2 • injectP k S w = ∑ i : S, ∑ j : S,
      w (pair i j) • (sq k S (δ i) (δ j) + sq k S (δ j) (δ i)) := by
    funext ⟨b,p⟩
    cases b
    · simp [Finset.sum_apply,sq,injectP]
    · simp [Finset.sum_apply,sq,injectP,δ,Pi.single_apply,mul_ite,
        smul_add,Finset.sum_add_distrib,order_rule,pair_comm (ordered p).2 (ordered p).1,
        two_smul]
  have hs : (2:k) • injectP k S w ∈ squareSpan k S := by
    rw [two_smul,← two_nsmul,hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (cross_in _ _)
  exact (Submodule.smul_mem_iff _ h2).mp hs

def probes (h2 : (2:k) ≠ 0) : ThirdProbes (projX k S) mu :=
  probesOfSquares (projX k S) mu (injectX k S) proj_inj mu_sym (sq k S) pure_cube (by
    intro a b
    let w := fun p => mu a b (true,p)
    have he : mu a b - mu (injectX k S (projX k S a)) (injectX k S (projX k S b)) =
        injectP k S w := by
      funext ⟨i,p⟩
      cases i
      · change product (lin a) (lin b) p - product (lin a) (lin b) p = 0
        rw [sub_self]
      · change w p - (contract 0 (lin a) p + contract 0 (lin b) p) = w p
        simp [contract]
    rw [he]
    exact square_in h2 w)

end Ext12.Perazzo
