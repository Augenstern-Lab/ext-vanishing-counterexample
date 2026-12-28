module

public import Ext12.Pictures
public import Ext12.BalanceGluing

/-! A concrete point for the fourth-degree rank comparison. In every
block the first 2646 cubic coordinates remember the two U-columns.
The remaining 43114 coordinates are available to test Y. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Five Function Module LinearMap Balance

abbrev Xv := Perazzo.X ℚ Vars
abbrev Tv := Perazzo.T ℚ Vars
abbrev UV := U ℚ
abbrev In := Explicit.Tests.Inputs

def grab (p : G × Bool × Vars) : Cols :=
  ⟨p.1.val*128+p.2.1.toNat*64+p.2.2.val,by
    have : p.2.1.toNat < 2 := by cases p.2.1 <;> decide
    omega⟩

theorem grab_inj : Injective grab := by
  rintro ⟨i,h,v⟩ ⟨j,l,w⟩ he
  have hh : h.toNat < 2 := by cases h <;> decide
  have hl : l.toNat < 2 := by cases l <;> decide
  have ha := congrArg Fin.val he
  simp only [grab] at ha
  have hi : i.val = j.val := by omega
  have hv : v.val = w.val := by omega
  have hc : h.toNat = l.toNat := by omega
  have hb : h = l := by cases h <;> cases l <;> simp_all
  exact Prod.ext (Fin.ext hi) (Prod.ext hb (Fin.ext hv))

def common : UV →ₗ[ℚ] (G → Bool → Xv) where
  toFun u t h i := u (grab (t,h,i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem common_onto : Surjective common := by
  intro x
  refine ⟨Function.extend grab (fun p => x p.1 p.2.1 p.2.2) 0,?_⟩
  funext t h i
  exact grab_inj.extend_apply (fun p => x p.1 p.2.1 p.2.2) 0 (t,h,i)

def remember (h : Bool) (u : UV) : Res → ℚ
  | .inl (l,v) => if h = l then u v else 0
  | .inr _ => 0

def spec : In := fun j h => {
  toFun := fun u => Sum.elim (common u (grp j) h) (remember h u ∘ layout.symm)
  map_add' := by
    intro x y
    funext r
    rcases r with i|z
    · rfl
    · obtain ⟨⟨l,v⟩|i,rfl⟩ := layout.surjective z <;> simp [remember,ite_add_ite]
  map_smul' := by
    intro c u
    funext r
    rcases r with i|z
    · rfl
    · obtain ⟨⟨l,v⟩|i,rfl⟩ := layout.surjective z <;> simp [remember,mul_ite] }

theorem grouped_spec : grouped (Perazzo.projX ℚ Vars) spec grp common :=
  fun _ _ _ => rfl

theorem see (j : Blocks) (h l : Bool) (v : Cols) (u : UV) :
    spec j h u (reserved l v) = if h = l then u v else 0 := by
  simp [spec,reserved,remember]

theorem spec_free (j : Blocks) (h : Bool) (r : Free) (u : UV) : spec j h u (free r) = 0 := by
  simp [spec,free,remember]

theorem spec_inj : independentBlocks spec := by
  intro j u v h
  funext l a
  have e := congrFun h (reserved l a)
  simpa only [Finset.sum_apply,see,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using e

abbrev AddrU := Cols × Fin 21
abbrev Addr := AddrU ⊕ Cell
abbrev Coefs := Addr → ℚ
abbrev Vectors := Blocks → Bool → Tv

def readU (x : Coefs) (v : Cols) (r : Fin 21) := x (.inl (v,r))
def readY (x : Coefs) (y : Extras) (r : One.Ix) := x (.inr (y,r))

def left (x : Coefs) (j : Blocks) (h l : Bool) (v : Cols) :=
  Two.paint (readU x v) j h l

def right (x : Coefs) (j : Blocks) (h : Bool) :=
  ∑ y, One.eval (readY x y) j h • D.eta j (Pi.single y 1)

def record (u : In) : Coefs →ₗ[ℚ] Vectors where
  toFun x := assemble u (left x) + right x
  map_add' x y := by
    have hl : left (x+y) = left x + left y := by
      funext j h l v
      exact congrFun (congrFun (congrFun
        (map_add Two.paint (readU x v) (readU y v)) j) h) l
    have hr : right (x+y) = right x + right y := by
      funext j h
      simp only [right,readY,One.eval,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_smul]
    rw [hl,hr,map_add]; abel
  map_smul' c x := by
    have hl : left (c • x) = c • left x := by
      funext j h l v
      exact congrFun (congrFun (congrFun
        (map_smul Two.paint c (readU x v)) j) h) l
    have hr : right (c • x) = c • right x := by
      funext j h
      simp only [right,readY,One.eval,Pi.smul_apply,smul_eq_mul,mul_assoc,
        ← Finset.mul_sum,mul_smul,Finset.smul_sum]
    rw [hl,hr,map_smul,RingHom.id_apply,smul_add]

theorem record_apply (u : In) (x : Coefs) (j : Blocks) (h : Bool) :
    record u x j h = (∑ l, u j l (left x j h l)) + right x j h := rfl

theorem right_free (x : Coefs) (j : Blocks) (h : Bool) (l : Free) :
    right x j h (free l) = ∑ y, One.eval (readY x y) j h * powers (idxY j y (free l)) := by
  simp only [right,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (extra_entry powers _ _ _)

theorem recoverY (t : G) (x : Coefs)
    (hz : ∀ j, grp j ≠ t → ∀ h (l : Free), record spec x j h (free l) = 0) :
    readY x = 0 := by
  apply delete_detect t
  intro j hj b l
  have h := hz j hj b l
  simpa only [record_apply,Pi.add_apply,Finset.sum_apply,spec_free,Finset.sum_const_zero,
    zero_add,right_free] using h

theorem right_zero (x : Coefs) (h : readY x = 0) : right x = 0 := by
  funext j i
  simp [right,h,One.eval]

theorem recover (t : G) (x : Coefs) (hz : ∀ j, grp j ≠ t → record spec x j = 0) :
    x = 0 := by
  have hy := recoverY t x fun j hj h l => by rw [hz j hj]; rfl
  have he (j) (hj : grp j ≠ t) (h : Bool) : left x j h = 0 := by
    apply spec_inj j
    have hd := congrFun (hz j hj) h
    rw [record_apply,right_zero x hy,Pi.zero_apply,Pi.zero_apply,add_zero] at hd
    simpa using hd
  funext a
  rcases a with ⟨v,i⟩ | ⟨y,i⟩
  · have hu := Two.outside t (readU x v) (fun j hj h l =>
      congrFun (congrFun (he j hj h) l) v)
    exact congrFun hu i
  · exact congrFun (congrFun hy y) i

theorem record_inj : Injective (record spec) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact recover 0 x (fun j _ => congrFun hx j)

theorem no_support : noGroupSupport grp (range (record spec)) := by
  rintro _ ⟨x,rfl⟩ t h
  rw [recover t x h,map_zero]

def outerCol (p : Two.Code) (w : UV) : Coefs :=
  Sum.elim (fun z => w z.1 * p z.2) 0

theorem outer_value (p : Two.Code) (w : UV) :
    record spec (outerCol p w) = rows (Balance.pack spec (Two.paint p)) w := by
  have hy : readY (outerCol p w) = 0 := rfl
  have hl : left (outerCol p w) = scaleRows (Two.paint p) w := by
    funext j h l v
    change Two.paint (w v • p) j h l = Two.paint p j h l * w v
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change assemble spec (left (outerCol p w)) + right (outerCol p w) = _
  rw [hl,right_zero _ hy,add_zero,rows_pack]

theorem cap : range (record spec) ⊓ range (assemble spec) = columnPart spec Two.paints := by
  apply le_antisymm
  · rintro _ ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
    have hz := recoverY 0 x (by
      intro j _ h l
      rw [← hy]
      simp [assemble,spec_free])
    change assemble spec (left x) + right x ∈ _
    rw [right_zero _ hz,add_zero]
    have he : left x = ∑ v, scaleRows (Two.paint (readU x v)) (vec v) := by
      funext j h l w
      simp [left,Finset.sum_apply,scaleRows,vec,Pi.single_apply,mul_ite]
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro v _
    rw [← rows_pack]
    exact Submodule.subset_span ⟨(⟨_,⟨readU x v,rfl⟩⟩,vec v),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨c,⟨p,rfl⟩⟩,w⟩,rfl⟩
    exact ⟨⟨_,outer_value p w⟩,⟨_,(rows_pack spec (Two.paint p) w).symm⟩⟩

end Ext12.Explicit.Grouped
