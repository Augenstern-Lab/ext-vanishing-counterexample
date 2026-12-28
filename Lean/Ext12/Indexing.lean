module

public import Ext12.Explicit

/-! The lexicographic triple offsets in the random-access table are
collision-free. Only one- and two-coordinate arithmetic is enumerated. -/
@[expose] public noncomputable section
namespace Ext12.Explicit

def start (a : Vars) := 64 + triples 66 - triples (64 - a.val + 2)
def width (a : Vars) := (64 - a.val) * (65 - a.val) / 2

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in
theorem two_indices : ∀ a b : Vars,
    64 ≤ start a ∧ start a + width a ≤ 45824 ∧ 64 - a.val ≤ width a ∧
    (a < b → start a + width a ≤ start b) ∧
    (a < b → width b + (64-a.val) ≤ width a) ∧
    (a ≤ b → (b.val-a.val) * (129-a.val-b.val) / 2 + width b = width a) := by
  decide +kernel

theorem index_bounds (a b c : Vars) (hab : a ≤ b) (_hbc : b ≤ c) :
    start a ≤ cubicIndex a b c ∧ cubicIndex a b c < start a + width a := by
  have ha := (two_indices a b).2.2.2.2.2 hab
  have hb := (two_indices b a).2.2.1
  change start a ≤ start a + (b.val-a.val) * (129-a.val-b.val) / 2 + (c.val-b.val) ∧
    start a + (b.val-a.val) * (129-a.val-b.val) / 2 + (c.val-b.val) < _
  omega

theorem index_inj (a b c d e f : Vars) (hab : a ≤ b) (hbc : b ≤ c)
    (hde : d ≤ e) (hef : e ≤ f) (h : cubicIndex a b c = cubicIndex d e f) :
    a = d ∧ b = e ∧ c = f := by
  have ha := index_bounds a b c hab hbc
  have hd := index_bounds d e f hde hef
  have had : a = d := by
    rcases lt_trichotomy a d with h'|h'|h'
    · have := (two_indices a d).2.2.2.1 h'; omega
    · exact h'
    · have := (two_indices d a).2.2.2.1 h'; omega
  subst d
  change start a + (b.val-a.val) * (129-a.val-b.val) / 2 + (c.val-b.val) =
    start a + (e.val-a.val) * (129-a.val-e.val) / 2 + (f.val-e.val) at h
  have h₁ := (two_indices a b).2.2.2.2.2 hab
  have h₂ := (two_indices a e).2.2.2.2.2 hde
  rcases lt_trichotomy b e with h'|h'|h'
  · have := (two_indices b e).2.2.2.2.1 h'; omega
  · subst e
    have hz : c.val - b.val = f.val - b.val := Nat.add_left_cancel h
    have hc : c.val = f.val := by
      rw [← Nat.sub_add_cancel (show b.val ≤ c.val from hbc),hz,
          Nat.sub_add_cancel (show b.val ≤ f.val from hef)]
    exact ⟨rfl,rfl,Fin.ext hc⟩
  · have := (two_indices e b).2.2.2.2.1 h'; omega

theorem read_sorted (t : Sym Vars 3) : ∃ a b c : Vars,
    a ≤ b ∧ b ≤ c ∧ t.toMultiset = ↑[a,b,c] ∧ pos (.inr t) = cubicIndex a b c := by
  let l := t.toMultiset.sort (· ≤ ·)
  have hl : l.length = 3 := (Multiset.length_sort ..).trans t.property
  have ex : ∃ a b c : Vars, l = [a,b,c] := by
    match l, hl with
    | [a,b,c], _ => exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,hh⟩ := ex
  have hs : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
  have he : (↑l : Multiset Vars) = t.toMultiset := Multiset.sort_eq ..
  rw [hh] at hs he
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at hs
  refine ⟨a,b,c,hs.1.1,hs.2.1,he.symm,?_⟩
  unfold pos
  simp [show t.toMultiset.sort (· ≤ ·) = _ from hh]

theorem right_index (t : Sym Vars 3) : 64 ≤ pos (.inr t) ∧ pos (.inr t) < 45824 := by
  obtain ⟨a,b,c,ha,hb,_,he⟩ := read_sorted t
  have hh := index_bounds a b c ha hb
  have ht := two_indices a b
  omega

theorem pos_injective : Function.Injective pos := by
  rintro (a|t) (b|s) h
  · exact congrArg Sum.inl (Fin.ext h)
  · change a.val = pos (.inr s) at h
    have := right_index s
    omega
  · change pos (.inr t) = b.val at h
    have := right_index t
    omega
  · obtain ⟨a,b,c,hab,hbc,et,ht⟩ := read_sorted t
    obtain ⟨d,e,f,hde,hef,es,hs⟩ := read_sorted s
    obtain ⟨rfl,rfl,rfl⟩ := index_inj a b c d e f hab hbc hde hef (ht.symm.trans (h.trans hs))
    exact congrArg Sum.inr (Subtype.ext (et.trans es.symm))

end Ext12.Explicit
