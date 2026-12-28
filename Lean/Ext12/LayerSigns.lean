module

public import Ext12.QuadraticLayer
public import Ext12.Characters

/-! The sign dimensions of the two concrete layers and of the kernel of
the quadratic product. This also shows that both flips preserve the actual
row and column constraints. -/
@[expose] public noncomputable section
namespace Ext12.Columns

open LinearMap Module Function Character Correction
open scoped TensorProduct
variable {k X V U Y J S : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]

theorem turn_constrain (a : I → X →ₗ[k] V) (z : Mat (Dual k V)) :
    constrain a (turn k I _ z) = swapDual k (I → X) (constrain a z) := by
  apply LinearMap.ext
  intro p
  change rowDual k V (turn k I _ z) (joint a p) =
    rowDual k V z (joint a (p.2,p.1))
  rw [rowDual_apply,rowDual_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change z i j (a i (p.1 j) + a j (p.2 i)) = z i j (a j (p.2 i) + a i (p.1 j))
  rw [add_comm]

def onThird (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] : Third k U Y →ₗ[k] Third k U Y :=
  onKer _ _ _ (turn_constrain (ctest k U Y))

theorem onThird_sq : Involutive (onThird k U Y) := fun _ => rfl

theorem third_signs [CharZero k] [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915) :
    finrank k (plus (k:=k) (V:=↥(Third k U Y)) (onThird k U Y)) = 8750322 ∧
    finrank k (minus (k:=k) (V:=↥(Third k U Y)) (onThird k U Y)) = 3499335 := by
  apply sign_sizes (V:=↥(Third k U Y)) (k:=k) _ onThird_sq (dim₃ hu hy)
  refine (kernel_trace _ _ _ (turn_constrain (ctest k U Y))
    (constrain_onto ctest_apart)).trans ?_
  rw [swapDual_trace,turn_trace,Subspace.dual_finrank_eq,(dims hu hy).2]
  norm_num [I]

variable [Fintype J] [Fintype S] [DecidableEq S]

theorem pts_dim (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (Pts k J S) = 262080 := by
  simp [Pts,finrank_pi_fintype,Perazzo.output_dimension hs,hj]

theorem second_signs [CharZero k] (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (plus (turn k Bool (Pts k J S))) = 786240 ∧
    finrank k (minus (turn k Bool (Pts k J S))) = 262080 := by
  apply sign_sizes _ turn_sq (dim₂ hj hs)
  rw [turn_trace,pts_dim hj hs]
  norm_num

namespace Params
variable (D : Data k J S U Y)

omit [Fintype J] in
theorem m₂_turn (z : U ⊗[k] U) :
    D.m₂ (exchange k U z) = turn k Bool (Pts k J S) (D.m₂ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    funext i j a
    exact (Perazzo.block k S).mu_comm (D.u a i v) (D.u a j u)
  | add x y hx hy => simp only [map_add,hx,hy]

def kerFlip : ker D.m₂ →ₗ[k] ker D.m₂ :=
  onKer _ _ _ D.m₂_turn

omit [Fintype J] in
theorem kerFlip_sq : Involutive D.kerFlip := onKer_sq _ _ _ _ exchange_sq

theorem kerFlip_signs [CharZero k] [FiniteDimensional k U]
    (hu : finrank k U = 1323) (hj : Fintype.card J = 63) (hs : Fintype.card S = 64)
    (h : Surjective D.m₂) :
    finrank k (plus D.kerFlip) = 89586 ∧ finrank k (minus D.kerFlip) = 612423 := by
  apply sign_sizes _ D.kerFlip_sq (D.m₂_nullity hu hj hs h)
  refine (kernel_trace _ _ _ D.m₂_turn h).trans ?_
  rw [exchange_trace,hu,turn_trace,pts_dim hj hs]
  norm_num

end Params
end Ext12.Columns
