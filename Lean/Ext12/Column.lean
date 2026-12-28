module

public import Ext12.Blocks
public import Ext12.TraceSigns

/-! The fixed quotient for the third layer. No assumption on the rank of
the large numerical specialization or on the size of the coefficient field. -/

@[expose] public noncomputable section
namespace Ext12.Columns
open Module LinearMap Function
open scoped TensorProduct

abbrev I := Fin 3
abbrev W (k : Type*) := I → k
abbrev Q (U Y : Type*) := (I → U) × Y
abbrev Rows (U Y : Type*) := I → Q U Y

variable {k U Y T J : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
  [AddCommGroup T] [Module k T]

def col (k Y : Type*) [Field k] [Module k U] [AddCommGroup Y] [Module k Y] (i : I) :
    U →ₗ[k] Q U Y :=
  (LinearMap.single k (fun _ : I => U) i).prod 0

def diag (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y] :
    U →ₗ[k] Rows U Y := LinearMap.pi (col k Y)

theorem diag_inj : Injective (diag k U Y) := by
  intro u v h
  have hh := congrArg (fun z : Rows U Y => (z 0).1 0) h
  simpa [diag,col] using hh

abbrev C (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y] :=
  Rows U Y ⧸ LinearMap.range (diag k U Y)

def unit (k : Type*) [Field k] (i : I) : W k := Pi.single i 1

def outer (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y] :
    W k →ₗ[k] Q U Y →ₗ[k] Rows U Y :=
  LinearMap.mk₂ k (fun w q i => w i • q)
    (by intros; funext; simp [add_smul])
    (by intros; funext; simp [mul_smul])
    (by intros; funext; simp [smul_add])
    (by intro c w q; funext i; exact smul_comm (w i) c q)

theorem outer_apply (w : W k) (q : Q U Y) (i : I) :
    outer k U Y w q i = w i • q := rfl

def coord (k U Y : Type*) [Field k] [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y] :
    W k →ₗ[k] Q U Y →ₗ[k] C k U Y :=
  (TensorProduct.curry ((range (diag k U Y)).mkQ.comp (TensorProduct.lift (outer k U Y))))

theorem coord_apply (w : W k) (q : Q U Y) :
    coord k U Y w q = (range (diag k U Y)).mkQ (outer k U Y w q) := rfl

theorem row_decomp (k : Type*) [Field k] [Module k U] [Module k Y] (v : Rows U Y) :
    ∑ i : I, outer k U Y (unit k i) (v i) = v := by
  funext j
  simp [Finset.sum_apply,outer_apply,unit,Pi.single_apply,ite_smul]

theorem coord_onto : Surjective (TensorProduct.lift (coord k U Y)) := by
  intro z
  obtain ⟨v,rfl⟩ := (range (diag k U Y)).mkQ_surjective z
  refine ⟨∑ i : I, unit k i ⊗ₜ[k] v i, ?_⟩
  rw [map_sum]
  simp only [TensorProduct.lift.tmul, coord_apply, ← map_sum,row_decomp]

theorem coord_faithful : Injective (coord k U Y (unit k 0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q h
  rw [coord_apply,← LinearMap.mem_ker,Submodule.ker_mkQ] at h
  obtain ⟨v,hv⟩ := h
  have h1 := congrArg (fun z : Rows U Y => (z 1).1 1) hv
  have hv0 : v = 0 := by simpa [diag,col,outer_apply,unit,Pi.single_apply] using h1
  rw [hv0,map_zero] at hv
  simpa [outer_apply,unit] using (congrFun hv 0).symm

theorem coord_relation (u : U) :
    ∑ i, coord k U Y (unit k i) (col k Y i u) = 0 := by
  change ∑ i, coord k U Y (unit k i) ((diag k U Y u) i) = 0
  simp only [coord_apply, ← map_sum, row_decomp]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩

/-- The quotient has exactly the intended dimension even on bad rank loci. -/
theorem dims [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915) :
    finrank k (Q U Y) = 583884 ∧ finrank k (C k U Y) = 1750329 := by
  have hq : finrank k (Q U Y) = 583884 := by
    simp [Q,I,Module.finrank_pi_fintype,hu,hy]
  have h := Submodule.finrank_quotient_add_finrank (range (diag k U Y))
  rw [LinearMap.finrank_range_of_inj diag_inj,hu] at h
  change finrank k (C k U Y) + 1323 = finrank k (I → Q U Y) at h
  rw [Module.finrank_pi_fintype] at h
  simp only [hq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact ⟨hq, by omega⟩

structure Params (k J T U Y : Type*) [Field k] [AddCommGroup T] [Module k T]
    [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y] where
  a : J → k
  b : J → k
  u : J → Bool → U →ₗ[k] T
  eta : J → Y →ₗ[k] T

namespace Params
variable (D : Params k J T U Y)

def label (j : J) : Dual k (W k) :=
  LinearMap.proj 0 + D.a j • LinearMap.proj 1 + D.b j • LinearMap.proj 2

def inc : Q U Y →ₗ[k] (J → T) where
  toFun q j := D.u j false (q.1 1 - D.a j • q.1 0) +
    D.u j true (q.1 2 - D.b j • q.1 0) + D.eta j q.2
  map_add' x y := by
    funext j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,add_sub_add_comm,map_add]
    abel
  map_smul' c x := by
    funext j
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_comm (D.a j) c,
      smul_comm (D.b j) c,← smul_sub,map_smul,smul_add]

def combine : Rows U Y →ₗ[k] (J → T) where
  toFun z j := D.inc (z 0) j + D.a j • D.inc (z 1) j + D.b j • D.inc (z 2) j
  map_add' z v := by funext j; simp [smul_add]; abel
  map_smul' c z := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply,map_smul,smul_comm (D.a j) c,
      smul_comm (D.b j) c,smul_add]

theorem combine_diag : range (diag k U Y) ≤ ker D.combine := by
  rintro _ ⟨u,rfl⟩
  rw [mem_ker]
  funext j
  simp [combine,inc,diag,col,show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

def view : C k U Y →ₗ[k] (J → T) :=
  (range (diag k U Y)).liftQ D.combine D.combine_diag

theorem coherent (w : W k) (q : Q U Y) (j : J) :
    D.view (coord k U Y w q) j = D.label j w • D.inc q j := by
  change D.combine (outer k U Y w q) j = _
  simp [combine,outer_apply,label,add_smul,mul_smul]

def frame : Frame k J T (Q U Y) (W k) (C k U Y) where
  label := D.label
  inc := D.inc
  view := D.view
  a := coord k U Y
  coherent := D.coherent
  onto := coord_onto
  base := unit k 0
  normal j := by simp [label,unit]
  faithful := coord_faithful

end Params
end Ext12.Columns
