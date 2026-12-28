module

public import Ext12.GroupedPoint

/-! A fixed source and target for the fourth system. The source uses
two ordered families of coefficients in the trace-free cells. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Grouped
open Columns Balance Module LinearMap Function

abbrev Var := Bool × Cols × Addr
abbrev Unknown := Var → ℚ
abbrev Pos4 := Blocks × Cols × Cols × (Bool × Sym Vars 2)
abbrev Maps := Blocks → Bool → UV →ₗ[ℚ] Tv
abbrev Enc := Maps × Maps

def slice (x : Unknown) (s : Bool) (v : Cols) (r : Addr) := x (s,v,r)

def functionOf (x : Unknown) (s : Bool) : UV →ₗ[ℚ] Coefs := Explicit.extend (slice x s)

theorem function_vec (x : Unknown) (s : Bool) (v : Cols) :
    functionOf x s (vec v) = slice x s v := extend_unit ..

def maps (u : In) (x : Unknown) (s : Bool) : Maps :=
  fun j h => (LinearMap.proj h).comp ((LinearMap.proj j).comp
    ((record u).comp (functionOf x s)))

theorem maps_at (u : In) (x : Unknown) (s : Bool) (v : UV) :
    rows (maps u x s) v = record u (functionOf x s v) := rfl

theorem maps_basis (u : In) (x : Unknown) (s : Bool) (v : Cols) (j : Blocks) (h : Bool) :
    maps u x s j h (vec v) = record u (slice x s v) j h := by
  change record u (functionOf x s (vec v)) j h = _
  rw [function_vec]

def encoded (u : In) (s : Bool) : Unknown →ₗ[ℚ] Maps where
  toFun x := maps u x s
  map_add' x y := by
    funext j h
    apply (Pi.basisFun ℚ Cols).ext
    intro v
    rw [Pi.basisFun_apply]
    change maps u (x+y) s j h (vec v) = maps u x s j h (vec v) + maps u y s j h (vec v)
    rw [maps_basis,maps_basis,maps_basis]
    exact congrFun (congrFun (map_add (record u) (slice x s v) (slice y s v)) j) h
  map_smul' c x := by
    funext j h
    apply (Pi.basisFun ℚ Cols).ext
    intro v
    rw [Pi.basisFun_apply]
    change maps u (c • x) s j h (vec v) = c • maps u x s j h (vec v)
    rw [maps_basis,maps_basis]
    exact congrFun (congrFun (map_smul (record u) c (slice x s v)) j) h

def both (u : In) : Unknown →ₗ[ℚ] Enc := (encoded u false).prod (encoded u true)

theorem both_inj : Injective (both spec) := by
  intro x y he
  have hs (s : Bool) : maps spec x s = maps spec y s := by
    cases s
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  funext ⟨s,v,r⟩
  have h := congrArg (fun f : Maps => rows f (vec v)) (hs s)
  change rows (maps spec x s) (vec v) = rows (maps spec y s) (vec v) at h
  rw [maps_at,maps_at,function_vec,function_vec] at h
  exact congrFun (record_inj h) r

def sumMu (u : In) (x : Maps) (j : Blocks) : UV →ₗ[ℚ] UV →ₗ[ℚ] Explicit.Tests.P :=
  ∑ h, Perazzo.mu.compl₁₂ (u j h) (x j h)

theorem sumMu_eq (u : In) (x : Maps) (j : Blocks) (v w : UV) :
    sumMu u x j v w = ∑ h, Perazzo.mu (u j h v) (x j h w) := by
  simp [sumMu]

def system (u : In) : Unknown →ₗ[ℚ] (Pos4 → ℚ) where
  toFun x r :=
    sumMu u (encoded u false x) r.1 (vec r.2.1) (vec r.2.2.1) r.2.2.2 -
    sumMu u (encoded u true x) r.1 (vec r.2.2.1) (vec r.2.1) r.2.2.2
  map_add' x y := by
    funext r
    simp only [map_add,sumMu_eq,Pi.add_apply,LinearMap.add_apply,Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    funext r
    simp only [map_smul,sumMu_eq,Pi.smul_apply,LinearMap.smul_apply,← Finset.smul_sum,
      RingHom.id_apply,smul_sub]

theorem system_eq (u : In) (x : Unknown) :
    x ∈ ker (system u) ↔
    ∀ j, fourthEq Perazzo.mu (u j) ((both u x).1 j) ((both u x).2 j) := by
  rw [mem_ker]
  constructor
  · intro hx j
    have he : sumMu u (both u x).1 j = (sumMu u (both u x).2 j).flip := by
      apply (Pi.basisFun ℚ Cols).ext
      intro v
      apply (Pi.basisFun ℚ Cols).ext
      intro w
      rw [Pi.basisFun_apply,Pi.basisFun_apply,LinearMap.flip_apply]
      funext p
      exact sub_eq_zero.mp (congrFun hx (j,v,w,p))
    intro v w
    rw [← sumMu_eq,← sumMu_eq,he,LinearMap.flip_apply]
  · intro hx
    funext ⟨j,v,w,p⟩
    change sumMu u (both u x).1 j (vec v) (vec w) p -
      sumMu u (both u x).2 j (vec w) (vec v) p = 0
    rw [sub_eq_zero,sumMu_eq,sumMu_eq,hx j (vec v) (vec w)]

theorem pure_null (a b : Tv) (ha : Perazzo.projX ℚ Vars a = 0)
    (hb : Perazzo.projX ℚ Vars b = 0) : Perazzo.mu a b = 0 := by
  change Perazzo.lin a = 0 at ha
  change Perazzo.lin b = 0 at hb
  funext ⟨i,p⟩
  cases i <;> simp [Perazzo.mu,Perazzo.muFun,ha,hb,Incidence.contract,Incidence.product]

theorem special_bound : finrank ℚ (ker (system spec)) ≤ 21 := by
  let L := (both spec).comp (ker (system spec)).subtype
  have hl : Injective L := both_inj.comp (Submodule.subtype_injective _)
  have hd : Fintype.card G * (Fintype.card Bool * finrank ℚ Xv) < finrank ℚ UV := by
    rw [finrank_pi,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,u_dim]
    decide
  have hn (b : Tv) (h : ∀ a, Perazzo.mu a b = 0) : b = 0 :=
    Perazzo.mu_radical b fun a => (Perazzo.mu_sym b a).trans (h a)
  have hc (z : ker (system spec)) (s : Bool) (v : UV) :
      rows (maps spec z.val s) v ∈ range (record spec) :=
    ⟨_,(maps_at _ _ _ _).symm⟩
  rw [← Two.paints_size]
  exact fourth_bound (S:=↥(ker (system spec))) grp (range (record spec)) Two.paints spec common
    spec_inj common_onto hd no_support cap (Perazzo.projX ℚ Vars) Perazzo.mu grouped_spec
    Perazzo.mu_sym hn pure_null Perazzo.squares_test L hl
    (fun z v => hc z false v) (fun z v => hc z true v)
    (fun z => (system_eq spec z.val).mp z.property)

end Ext12.Explicit.Grouped
