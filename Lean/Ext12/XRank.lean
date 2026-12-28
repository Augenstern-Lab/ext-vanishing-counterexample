module

public import Ext12.BlockTests
public import Ext12.PowerRank

/-! Each pair of projections to the linear variables is jointly onto. -/
@[expose] public noncomputable section
namespace Ext12.Explicit
open LinearMap Module Function Columns

def xOffset (v : Cols) := v.val * 2 * 45824
def xAtom (j : Blocks) (p : Bool × Vars) :=
  (j.val * 1323 * 2 + p.1.toNat) * 45824 + p.2.val

theorem x_inj : Injective xOffset := by
  intro i j he
  unfold xOffset at he
  exact Fin.ext (by omega)

theorem xAtom_inj (j : Blocks) : Injective (xAtom j) := by
  rintro ⟨b,i⟩ ⟨c,l⟩ h
  simp only [xAtom] at h
  have ht : b.toNat = c.toNat := by omega
  have hb : b = c := by cases b <;> cases c <;> simp_all
  have hi : i.val = l.val := by omega
  exact Prod.ext hb (Fin.ext hi)

def xSample (E : Data ℚ Blocks Vars (U ℚ) (Y ℚ)) (j : Blocks) : U ℚ →ₗ[ℚ] ((Bool × Vars) → ℚ) :=
  LinearMap.pi fun p =>
    (LinearMap.proj (Sum.inl p.2)).comp (E.u j p.1)

theorem generic_entry (E : Data ℚ Blocks Vars (U ℚ) (Y ℚ)) (j : Blocks) (v : Cols) (p : Bool × Vars) :
    xSample E j (Pi.single v 1) p = E.u j p.1 (Pi.single v 1) (.inl p.2) := rfl

theorem xEntry (j : Blocks) (v : Cols) (p : Bool × Vars) :
    xSample D j (Pi.single v 1) p = powers (xOffset v + xAtom j p) := by
  rw [generic_entry,D,input_entry]
  apply congrArg powers
  unfold idxU xOffset xAtom
  simp only [pos]
  omega

theorem x_onto (j : Blocks) : Surjective (xSample D j) := by
  rw [← LinearMap.dualMap_injective_iff]
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have ht := sparse_powers xOffset (xAtom j) x_inj (xAtom_inj j)
    (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]; decide)
    (fun r => f (Pi.single r 1)) (by
      intro v
      have hh : f (xSample D j (Pi.single v 1)) = 0 := LinearMap.congr_fun hf (Pi.single v 1)
      rw [expansion] at hh
      simp only [xEntry] at hh
      exact hh)
  apply LinearMap.ext
  intro z
  rw [expansion]
  simp [ht]

theorem x_joint (E : Data ℚ Blocks Vars (U ℚ) (Y ℚ)) (j : Blocks)
    (ho : Surjective (xSample E j)) :
    Surjective (LinearMap.pi (fun i => (Perazzo.projX ℚ Vars).comp (E.u j i))) := by
  intro y
  obtain ⟨v,h⟩ := ho (uncurry y)
  exact ⟨v,funext fun i => funext fun a => congrFun h (i,a)⟩

theorem fixed_x (j : Blocks) :
    Surjective (LinearMap.pi (fun i => (Perazzo.projX ℚ Vars).comp (D.u j i))) :=
  x_joint D j (x_onto j)

end Ext12.Explicit
