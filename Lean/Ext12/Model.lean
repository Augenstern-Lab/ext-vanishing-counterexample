module
public import Ext12.Perazzo
public import Ext12.Pairings
public import Ext12.LayerCover

/-! The rational-table family. The size, the entire socle, failure of
self-injectivity and the free cover require no generic-rank hypotheses. -/

@[expose] public noncomputable section
namespace Ext12.Columns
open LinearMap Module Homology

def dualBasis (k : Type) [Field k] (i : I) : Dual k (Dual k (W k)) :=
  Dual.eval k (W k) (unit k i)

variable {k U Y J S : Type} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
  [Fintype S] [DecidableEq S] [Fintype J]

theorem expand (w : W k) : ∑ i : I, w i • unit k i = w := by
  funext j
  simp [Finset.sum_apply,unit,Pi.single_apply,mul_ite]

theorem dualBasis_sep (s : Dual k (W k)) (h : ∀ i, dualBasis k i s = 0) : s = 0 := by
  apply LinearMap.ext
  intro w
  have hh (i : I) : s (unit k i) = 0 := h i
  rw [← expand w]
  simp [map_sum,hh]

abbrev Data (k J S U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] := Params k J (Perazzo.T k S) U Y

namespace Params

variable (D : Data k J S U Y) (A : Pairing k U Y)

abbrev tbl : Table k (Q U Y) (J → Perazzo.P k S) (Dual k (C k U Y)) (Dual k (W k)) :=
  (Perazzo.block k S).table D.frame (A.cubic D)

theorem tbl_perfect : (D.tbl A).Perfect :=
  (Perazzo.block k S).perfect D.frame (A.cubic D)

theorem top_dim : finrank k (Dual k (W k)) = 3 := by
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin]

theorem type_three : finrank k (D.tbl A).socle = 3 := by
  rw [Table.socle_dim _ (D.tbl_perfect A),top_dim]

theorem nonGorenstein : ¬ Module.Injective (D.tbl A).R (D.tbl A).R :=
  (D.tbl A).not_self_injective (by rw [top_dim]; decide)

abbrev pres := (D.tbl A).presentation (dualBasis k)
abbrev K := LinearMap.ker (D.pres A)
abbrev Jt := Homology.rowCol (D.K A)
abbrev piR := Homology.rowProduct (D.K A)

variable [FiniteDimensional k U] [FiniteDimensional k Y]

theorem size (hu : finrank k U = 1323) (hy : finrank k Y = 579915)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (D.tbl A).R = 2596297 := by
  obtain ⟨hq,hc⟩ := dims hu hy
  rw [Table.dim, hq, Subspace.dual_finrank_eq, hc, top_dim, finrank_pi_fintype]
  simp [Perazzo.output_dimension hs,hj]

theorem onto : Function.Surjective (D.pres A) :=
  (D.tbl A).presentation_surj (dualBasis k) (D.tbl_perfect A) dualBasis_sep

open CategoryTheory Abelian

theorem criterion :
    (Subsingleton (Ext (ModuleCat.of (D.tbl A).R (Canonical k (D.tbl A).R))
      (ModuleCat.of (D.tbl A).R (D.tbl A).R) 1) ∧
     Subsingleton (Ext (ModuleCat.of (D.tbl A).R (Canonical k (D.tbl A).R))
      (ModuleCat.of (D.tbl A).R (D.tbl A).R) 2)) ↔
    Function.Bijective ((D.piR A).restrictScalars k) :=
  vanishings_iff_rowProduct_bijective (Canonical.equiv k _) Canonical.equiv_smul
    (D.pres A) (D.onto A)

end Params
end Ext12.Columns
