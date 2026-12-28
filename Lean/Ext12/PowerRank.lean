module

public import Ext12.SparsePowers
public import Ext12.Indexing
public import Ext12.Coverage

/-! Ranks of the two rectangular maps for the specific rational powers.
Descartes' rule works directly, without ever expanding the large entries. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open Columns Module LinearMap Function

theorem sparse_powers {R B : Type} [Fintype R] [Fintype B]
    (x : R → ℕ) (d : B → ℕ) (hx : Injective x) (hd : Injective d)
    (size : Fintype.card B ≤ Fintype.card R) (c : B → ℚ)
    (hz : ∀ i, ∑ j, c j * powers (x i + d j) = 0) : ∀ j, c j = 0 := by
  have hm : 0 < M := by unfold M; exact Nat.pow_pos (by decide)
  have hn : 1 < 2*M+1 := by omega
  have ht : 1 < (10:ℚ) ^ (80*M) := one_lt_pow₀ (by norm_num) (by omega)
  have he : Injective powers :=
    (pow_right_strictMono₀ ht).injective.comp (pow_right_strictMono₀ hn).injective
  apply Sparse.unique (fun i => powers (x i)) (fun j => (2*M+1) ^ d j)
    (he.comp hx) (fun _ => pow_pos (lt_trans zero_lt_one ht) _)
    ((pow_right_strictMono₀ hn).injective.comp hd) size c
  intro i
  have h (j : B) : powers (x i) ^ ((2*M+1)^d j) = powers (x i + d j) := by
    unfold powers
    rw [pow_add,← pow_mul]
  simp_rw [h]
  exact hz i

theorem atom_card : Fintype.card (Incidence.Atom Vars) = 45824 := by
  rw [← finrank_pi (R:=ℚ)]
  exact Perazzo.atom_dimension (Fintype.card_fin _)

def firstOffset (j : Blocks) (p : Bool × Cols) :=
  (j.val * 1323 * 2 + p.2.val * 2 + p.1.toNat) * 45824

def secondOffset (j : Blocks) (v : Extras) :=
  nu + (j.val * 579915 + v.val) * 45824

theorem first_inj (j : Blocks) : Injective (firstOffset j) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  cases b <;> cases c <;> simp only [firstOffset,show false.toNat = 0 from rfl, show true.toNat = 1 from rfl] at h
  · have he : x.val = y.val := by omega
    exact Prod.ext rfl (Fin.ext he)
  · omega
  · omega
  · have he : x.val = y.val := by omega
    exact Prod.ext rfl (Fin.ext he)

theorem second_inj (j : Blocks) : Injective (secondOffset j) := by
  intro x y h
  unfold secondOffset at h
  exact Fin.ext (by omega)

theorem pair_formula (j : Blocks) (v : U ℚ × U ℚ) (r : Incidence.Atom Vars) :
    D.embedPair j v r =
    ∑ p : Bool × Cols, (if p.1 then v.2 p.2 else v.1 p.2) *
      powers (pos r + firstOffset j p) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [D,Params.embedPair,params,extend,LinearMap.coprod_apply,Pi.add_apply,
    coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,idxU,
    firstOffset,add_comm (pos r),Bool.false_eq_true,ite_false,ite_true]

theorem fixed_separate : D.separate := by
  intro j
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ht := sparse_powers pos (firstOffset j) pos_injective (first_inj j)
    (by rw [atom_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; decide)
    (fun p => if p.1 then v.2 p.2 else v.1 p.2)
    (fun r => (pair_formula j v r).symm.trans (congrFun hv r))
  exact Prod.ext (funext fun i => ht (false,i)) (funext fun i => ht (true,i))

theorem fixed_coverage : D.covers := coverage powers fixed_separate

theorem expansion {T : Type} [Fintype T] [DecidableEq T] (f : Dual ℚ (T → ℚ)) (z : T → ℚ) :
    f z = ∑ i : T, f (Pi.single i 1) * z i := by
  have he : (∑ i, z i • (Pi.single i 1 : T → ℚ)) = z := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = f (∑ i, z i • (Pi.single i 1 : T → ℚ)) := congrArg f he.symm
    _ = _ := by simp [map_sum,mul_comm]

theorem fixed_eta (j : Blocks) : Surjective (D.eta j) := by
  rw [← LinearMap.dualMap_injective_iff]
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have ht := sparse_powers (secondOffset j) pos (second_inj j) pos_injective
    (by rw [atom_card,Fintype.card_fin]; decide) (fun r => f (Pi.single r 1)) (by
      intro i
      have hh : f (D.eta j (Pi.single i 1)) = 0 := LinearMap.congr_fun hf (Pi.single i 1)
      rw [expansion] at hh
      simp only [D,extra_entry,idxY,secondOffset] at hh ⊢
      exact hh)
  apply LinearMap.ext
  intro z
  rw [expansion]
  simp [ht]

theorem fixed_local : D.localOnto := by
  intro j z
  obtain ⟨y,hy⟩ := fixed_eta j z
  exact ⟨(0,y),by simp [Params.inc,hy]⟩

end Ext12.Explicit
