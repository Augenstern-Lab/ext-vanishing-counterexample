module

public import Ext12.BlockTests
public import Ext12.Upper
public import Ext12.BalanceChoice

/-! The degree-three system in the coordinates of the local encoder. -/
@[expose] public noncomputable section
namespace Ext12.Columns.Params
open LinearMap Module Function Balance
variable {k U Y J S L : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]
    [DecidableEq J]

abbrev Family (k U J S : Type) [Field k] [AddCommGroup U] [Module k U] :=
  J → Bool → U →ₗ[k] Dual k (Perazzo.P k S)

def deposit (k S : Type) [Field k] (j : J) (h : Bool) :
    Perazzo.P k S →ₗ[k] Sec k J S :=
  (LinearMap.single k (fun _ : Bool => Pts k J S) h).comp
    (LinearMap.single k (fun _ : J => Perazzo.P k S) j)

omit [Fintype S] [DecidableEq S] in
theorem deposits (x : Sec k J S) : ∑ j, ∑ h, deposit k S j h (x h j) = x := by
  funext b a
  cases b <;> simp [deposit,Finset.sum_apply,Pi.single_apply]

def extract : (U →ₗ[k] Dual k (Sec k J S)) →ₗ[k] Family k U J S where
  toFun f j h := (deposit k S j h).dualMap.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (D : Data k J S U Y)

theorem extract_pair (f : U →ₗ[k] Dual k (Sec k J S)) (q : Q U Y) (u v : U) :
    pairEval Perazzo.mu D.u (extract f) (D.inc q) u v = f v (D.op₂ q u) := by
  rw [pairEval_apply]
  have he := congrArg (f v) (deposits (D.op₂ q u))
  simp only [map_sum] at he
  exact he

def lhs3 : D.system3 →ₗ[k] Family k U J S :=
  extract.comp ((LinearMap.fst k _ _).comp D.system3.subtype)

def rhs3 : D.system3 →ₗ[k] Family k U J S :=
  extract.comp ((LinearMap.snd k _ _).comp D.system3.subtype)

theorem third_tests (s : D.system3) (q : Q U Y) (u v : U) :
    pairEval Perazzo.mu D.u (D.lhs3 s) (D.inc q) u v =
      pairEval Perazzo.mu D.u (D.rhs3 s) (D.inc q) v u := by
  simp only [lhs3,rhs3,LinearMap.comp_apply,extract_pair]
  exact s.property q u v

theorem third_detect (h : Surjective D.m₂) (s : D.system3)
    (hs : ∀ q u v, pairEval Perazzo.mu D.u (D.lhs3 s) (D.inc q) u v = 0) : s = 0 := by
  have hz (q u v) : s.val.1 v (D.op₂ q u) = 0 := by
    rw [← D.extract_pair]
    exact hs q u v
  apply Subtype.ext
  apply Prod.ext
  · apply LinearMap.ext
    intro v
    exact D.op₂_total h _ fun q u => hz q u v
  · apply LinearMap.ext
    intro u
    exact D.op₂_total h _ fun q v => (s.property q u v).symm.trans (hz q u v)

def testFull (b : Basis L k U) := ∀ v w,
  range ((samples Perazzo.mu D.u (b v) (b w)).comp D.inc) =
    range (samples Perazzo.mu D.u (b v) (b w))

set_option maxHeartbeats 250000 in
theorem third_estimate [Nonempty S] (h2 : (2:k) ≠ 0) (h : Surjective D.m₂)
    (hx : ∀ j, Surjective (LinearMap.pi (fun i => (Perazzo.projX k S).comp (D.u j i))))
    (b : Basis L k U) (ht : D.testFull b)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k D.system3 ≤ 11547648 := by
  let _ : AddCommGroup ↥(D.system3) :=
    @Submodule.addCommGroup k (TwoForms k U (Sec k J S)) _ _ _ D.system3
  refine le_trans (third_bound_on_image (S:=↥(D.system3)) (X:=Perazzo.X k S) (T:=Perazzo.T k S)
    (P:=Perazzo.P k S) (Q:=Q U Y) (H:=Bool) (J:=J) (U:=U) (p:=Perazzo.projX k S) (μ:=Perazzo.mu)
    (Perazzo.probes h2) h2 D.u hx D.lhs3 D.rhs3 D.inc b ht ?_ ?_) ?_
  · intro s q v w
    exact D.third_tests s q v w
  · intro s hh
    exact D.third_detect h s hh
  · rw [hj,Fintype.card_bool,finrank_pi,hs]
    decide

end Ext12.Columns.Params
