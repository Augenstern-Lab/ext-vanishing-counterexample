module

public import Ext12.Five
public import Ext12.RationalLow

/-! A sparse specialization of the extra coordinates. Each group of
five coordinates uses different block labels. Padding to 45825 rows
per block makes the cyclic assignment easy to invert. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Five
open Columns Function Incidence

abbrev Atom64 := Atom Vars
abbrev Addr := Blocks × Atom64
abbrev Src := Addr × Bool × Bool
abbrev Test := Extras × Co

def tag (x : Addr) : Fin 5 := ⟨Explicit.pos x.2 % 5, Nat.mod_lt _ (by decide)⟩
def digit (i : Fin 5) : Blocks := i.castLE (by decide)
def group (x : Addr) : Blocks := x.1 + digit (tag x)
def assign (x : Addr) : Extras :=
  ⟨(group x).val * 9165 + Explicit.pos x.2 / 5,by
    have := pos_lt x.2
    have := (group x).isLt
    omega⟩

theorem restore (x : Addr) : group x - digit (tag x) = x.1 := add_sub_cancel_right _ _

theorem same (x y : Addr) (h : assign x = assign y) :
    group x = group y ∧ Explicit.pos x.2 / 5 = Explicit.pos y.2 / 5 := by
  have he := congrArg Fin.val h
  have hx := pos_lt x.2
  have hy := pos_lt y.2
  simp only [assign] at he
  exact ⟨Fin.ext (by omega),by omega⟩

theorem recover (x y : Addr) (h : assign x = assign y) (ht : tag x = tag y) : x = y := by
  obtain ⟨hg,hq⟩ := same x y h
  apply Prod.ext
  · rw [← restore x,← restore y,hg,ht]
  · apply pos_injective
    have hh := congrArg Fin.val ht
    simp only [tag] at hh
    omega

def perm (x : Addr) := Equiv.swap (0 : Fin 5) (tag x)
def labels (x : Addr) (i : Fin 5) := group x - digit (perm x i)

theorem labels_inj (x : Addr) : Injective (labels x) := by
  intro i j h
  have hh : digit (perm x i) = digit (perm x j) := sub_right_injective (b:=group x) h
  exact (perm x).injective (Fin.ext (congrArg (Fin.val (n:=63)) hh))

theorem initial (x : Addr) : x.1 = labels x 0 := by simp only [labels,perm,Equiv.swap_apply_left,restore]

theorem other (x y : Addr) (h : assign y = assign x) (hne : y ≠ x) :
    y.1 = labels x 1 ∨ y.1 = labels x 2 ∨ y.1 = labels x 3 ∨ y.1 = labels x 4 := by
  obtain ⟨i,hi⟩ := (perm x).surjective (tag y)
  have hh : y.1 = labels x i := by rw [labels,hi,← (same y x h).1,restore]
  have hn : i ≠ 0 := by
    intro e
    subst i
    simp only [perm,Equiv.swap_apply_left] at hi
    exact hne (recover y x h hi.symm)
  fin_cases i
  · exact (hn rfl).elim
  · exact .inl hh
  · exact .inr (.inl hh)
  · exact .inr (.inr (.inl hh))
  · exact .inr (.inr (.inr hh))

def sparse (r : Test) (c : Src) : ℚ :=
  entry c.1.1 c.2.1 c.2.2 r.2 * (if assign c.1 = r.1 then 1 else 0)

theorem sparse_kernel (v : Src → ℚ) (hv : ∀ r, ∑ c, sparse r c * v c = 0) :
    ∀ c, v c = 0 := by
  rintro ⟨x,h,l⟩
  let f (t : Addr) (m n : Bool) := (if assign t = assign x then (1:ℚ) else 0) * v (t,m,n)
  have hz (r : Co) : ∑ s : Addr, ∑ m, ∑ n, entry s.1 m n r * f s m n = 0 := by
    simpa only [Fintype.sum_prod_type (α₁:=Addr), Fintype.sum_prod_type (α₁:=Bool),sparse,
      f,mul_assoc] using hv (assign x,r)
  have hs (t : Addr) (ht : t ≠ x) :
      t.1 = labels x 1 ∨ t.1 = labels x 2 ∨ t.1 = labels x 3 ∨ t.1 = labels x 4 ∨ f t = 0 := by
    by_cases he : assign t = assign x
    · have := other x t he ht
      tauto
    · exact .inr (.inr (.inr (.inr (by funext i j; simp [f,he]))))
  simpa [f] using five Prod.fst f hz x (labels x) (labels_inj x) (initial x) hs h l

end Ext12.Explicit.Five
