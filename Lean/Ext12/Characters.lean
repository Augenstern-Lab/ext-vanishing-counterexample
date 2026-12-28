module

public import Ext12.Correction
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Characters of flips and their invariant kernels. The restriction
formula uses an arbitrary linear section, with no equivariance required. -/
@[expose] public noncomputable section
namespace Ext12.Character
open Module LinearMap Function
open scoped TensorProduct

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

def onKer (f : V →ₗ[k] W) (s : V →ₗ[k] V) (t : W →ₗ[k] W)
    (h : ∀ x, f (s x) = t (f x)) : ker f →ₗ[k] ker f :=
  s.restrict (by intro x hx; rw [mem_ker,h,mem_ker.mp hx,map_zero])

theorem onKer_sq (f : V →ₗ[k] W) (s : V →ₗ[k] V) (t : W →ₗ[k] W)
    (h : ∀ x, f (s x) = t (f x)) (hs : Involutive s) :
    Involutive (onKer f s t h) := fun x => Subtype.ext (hs x)

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem kernel_trace (f : V →ₗ[k] W) (s : V →ₗ[k] V) (t : W →ₗ[k] W)
    (h : ∀ x, f (s x) = t (f x)) (hf : Surjective f) :
    trace k (ker f) (onKer f s t h) = trace k V s - trace k W t := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
  have hg' (w : W) : f (g w) = w := LinearMap.congr_fun hg w
  let p : V →ₗ[k] ker f :=
    (s - g.comp (t.comp f)).codRestrict _ (by
      intro x
      change f (s x - g (t (f x))) = 0
      rw [map_sub,h,hg',sub_self])
  have hp : p.comp (ker f).subtype = onKer f s t h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change s x - g (t (f x)) = s x
    rw [mem_ker.mp x.property,map_zero,map_zero,sub_zero]
  have ht : (t.comp f).comp g = t := by rw [LinearMap.comp_assoc,hg,LinearMap.comp_id]
  have : Module.Free k (ker f) := Module.Free.of_divisionRing k _
  rw [← hp,trace_comp_comm']
  change trace k V (s - g.comp (t.comp f)) = _
  rw [map_sub,trace_comp_comm' (t.comp f) g,ht]

omit [FiniteDimensional k V] [FiniteDimensional k W] in
theorem traces {s : V →ₗ[k] V} {t : W →ₗ[k] W} (e : V ≃ₗ[k] W)
    (h : ∀ x, e (s x) = t (e x)) : trace k V s = trace k W t := by
  have he : e.conj s = t := by
    apply LinearMap.ext
    intro w
    change e (s (e.symm w)) = t w
    rw [h,e.apply_symm_apply]
  rw [← he,trace_conj']

theorem sign_sizes [CharZero k] (s : V →ₗ[k] V) (hs : Involutive s)
    {p m : ℕ} (hd : finrank k V = p + m) (ht : trace k V s = (p : k) - (m : k)) :
    finrank k (Correction.plus s) = p ∧ finrank k (Correction.minus s) = m := by
  let A := Correction.plus s
  let B := Correction.minus s
  have : Module.Free k A := Module.Free.of_divisionRing k _
  have : Module.Free k B := Module.Free.of_divisionRing k _
  let e := Correction.decompose s hs two_ne_zero
  have ht' := traces (s := (LinearMap.id : A →ₗ[k] A).prodMap (-LinearMap.id : B →ₗ[k] B))
    (t:=s) e (by
      intro x
      change x.1.val + (-x.2.val) = s (x.1.val + x.2.val)
      rw [map_add, Correction.onPlus, Correction.onMinus])
  rw [trace_prodMap',map_neg,trace_id,trace_id,ht] at ht'
  have h := e.finrank_eq
  rw [hd,finrank_prod] at h
  change finrank k A + finrank k B = p + m at h
  rw [← sub_eq_add_neg] at ht'
  have hnat : finrank k A + m = p + finrank k B := by
    apply Nat.cast_injective (R:=k)
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_eq_sub_iff_add_eq_add.mp ht'
  change finrank k A = p ∧ finrank k B = m
  omega

def exchange (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] V →ₗ[k] V ⊗[k] V := (TensorProduct.comm k V V).toLinearMap

omit [FiniteDimensional k V] in
theorem exchange_sq : Involutive (exchange k V) := by
  intro x
  exact (TensorProduct.comm k V V).symm_apply_apply x

theorem exchange_trace : trace k _ (exchange k V) = (finrank k V : k) := by
  let b := Module.finBasis k V
  let c := b.tensorProduct b
  rw [trace_eq_matrix_trace k c,Matrix.trace,Fintype.sum_prod_type]
  have hh (i j : Fin (finrank k V)) : exchange k V (c (i,j)) = c (j,i) := by
    simp [exchange,c]
  simp [Matrix.diag_apply,toMatrix_apply,hh,Basis.repr_self,Finsupp.single_apply,
    eq_comm]

def turn (k I V : Type) [Field k] [AddCommGroup V] [Module k V] :
    (I → I → V) →ₗ[k] (I → I → V) where
  toFun z i j := z j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional k V] in
theorem turn_sq {I : Type} : Involutive (turn k I V) := fun _ => rfl

theorem turn_trace {I : Type} [Fintype I] :
    trace k _ (turn k I V) = Fintype.card I * (finrank k V : k) := by
  classical
  let a (i j : I) : V →ₗ[k] (I → I → V) :=
    (LinearMap.single k (fun _ : I => I → V) i).comp (LinearMap.single k (fun _ : I => V) j)
  let b (i j : I) : (I → I → V) →ₗ[k] V :=
    (LinearMap.proj j : (I → V) →ₗ[k] V).comp (LinearMap.proj i)
  have h : turn k I V = ∑ i : I, ∑ j : I, (a i j).comp (b j i) := by
    apply LinearMap.ext
    intro x
    funext i j
    simp [a,b,LinearMap.sum_apply,Finset.sum_apply,Pi.single_apply,turn,ite_apply]
  have h' (i j : I) : (b j i).comp (a i j) = if i = j then LinearMap.id else 0 := by
    apply LinearMap.ext
    intro x
    by_cases hij : i = j
    · subst j; simp [a,b]
    · simp [a,b,hij,Ne.symm hij]
  rw [h,map_sum]
  have h'' (i j : I) : trace k _ ((a i j).comp (b j i)) =
      trace k _ (if i = j then (LinearMap.id : V →ₗ[k] V) else 0) := by
    rw [trace_comp_comm', h']
  simp_rw [map_sum,h'']
  simp [apply_ite,trace_id]

def swapDual (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Dual k (V × V) →ₗ[k] Dual k (V × V) :=
  (LinearEquiv.prodComm k V V).toLinearMap.dualMap

omit [FiniteDimensional k V] in
theorem swapDual_trace [CharZero k] : trace k _ (swapDual k V) = 0 := by
  let u := (LinearMap.id : V →ₗ[k] V).prodMap (-LinearMap.id : V →ₗ[k] V)
  let e := LinearEquiv.ofInvolutive (u.dualMap) (by
    intro x
    apply LinearMap.ext
    intro y
    change x (y.1,- -y.2) = x y
    rw [neg_neg])
  have he : trace k _ (swapDual k V) = trace k _ (-swapDual k V) := by
    apply traces e
    intro x
    apply LinearMap.ext
    intro y
    change x (-y.2,y.1) = -x (y.2,-y.1)
    rw [← map_neg,Prod.neg_mk,neg_neg]
  have he' := he.trans (map_neg (trace k (Dual k (V × V))) (swapDual k V))
  exact (mul_eq_zero.mp (show 2 * trace k _ (swapDual k V) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he')).resolve_left two_ne_zero

end Ext12.Character
