module

public import Ext12.Rays

/-! Three contractions in three dimensions. A coordinate missing from a
given pair allows all three target matrices to be prescribed separately. -/
@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Function
variable {k : Type} [Field k]

abbrev Cubes (k : Type) [Field k] := I → I → I → Dual k (W k)

def three (k : Type) [Field k] : Cubes k →ₗ[k] Mat k × Mat k × Mat k where
  toFun z := (fun j n => ∑ i, z i j n (unit k i),
    fun i n => ∑ j, z i j n (unit k j),fun i j => ∑ n, z i j n (unit k n))
  map_add' := by
    intros
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i j <;> simp [Finset.sum_add_distrib]
  map_smul' := by
    intros
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i j <;> simp [Finset.mul_sum]

abbrev Clear (k : Type) [Field k] := ker (three k)

theorem clear_iff (z : Cubes k) : z ∈ Clear k ↔
    (∀ j n, ∑ i, z i j n (unit k i) = 0) ∧
    (∀ i n, ∑ j, z i j n (unit k j) = 0) ∧
    (∀ i j, ∑ n, z i j n (unit k n) = 0) := by
  rw [mem_ker]
  simp only [three,coe_mk,AddHom.coe_mk,Prod.mk_eq_zero,funext_iff,Pi.zero_apply]

def miss (i j : I) := (missing i j).choose

def assign (v : Mat k) (i j n : I) : Dual k (W k) :=
  (if i = miss j n then v j n else 0) • LinearMap.proj i

theorem assign_test (v : Mat k) (i j n : I) :
    assign v i j n (unit k i) = (if i = miss j n then v j n else 0) ∧
    assign v i j n (unit k j) = 0 ∧ assign v i j n (unit k n) = 0 := by
  by_cases h : i = miss j n
  · subst i
    have hm : miss j n ≠ j ∧ miss j n ≠ n := (missing j n).choose_spec
    simp [assign,unit,hm.1,hm.2]
  · simp [assign,h]

theorem three_onto : Surjective (three k) := by
  rintro ⟨a,b,c⟩
  refine ⟨fun i j n => assign a i j n + assign b j i n + assign c n i j, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i j <;>
    simp [three,(assign_test _ _ _ _).1,(assign_test _ _ _ _).2.1,(assign_test _ _ _ _).2.2]

theorem clear_dim : finrank k (Clear k) = 54 := by
  have h := (three k).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr three_onto,finrank_top] at h
  simp [Mat,Cubes,I,finrank_pi_fintype,finrank_prod,Subspace.dual_finrank_eq,W] at h
  unfold Clear
  exact Nat.add_left_cancel (show 27 + finrank k (ker (three k)) = 27 + 54 from h)

def cube (u v w : W k) (f : Dual k (W k)) : Cubes k :=
  fun i j n => (u i * v j * w n) • f

theorem cube_mem (u v w : W k) (f : Dual k (W k))
    (hu : ∑ i, u i * f (unit k i) = 0)
    (hv : ∑ j, v j * f (unit k j) = 0)
    (hw : ∑ n, w n * f (unit k n) = 0) : cube u v w f ∈ Clear k := by
  rw [clear_iff]
  refine ⟨?_,?_,?_⟩
  · intro j n
    simpa [cube,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using
      congrArg ((v j * w n) * ·) hu
  · intro i n
    simpa [cube,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using
      congrArg ((u i * w n) * ·) hv
  · intro i j
    simpa [cube,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using
      congrArg ((u i * v j) * ·) hw

end Ext12.Columns
