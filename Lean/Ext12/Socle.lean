module

public import Ext12.Local

/-! The maximal ideal, the annihilator and the socle in layer coordinates. -/
@[expose] public section
noncomputable section
namespace Ext12.Table
open Unitization IsLocalRing Module
variable {k Q P B S : Type*} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup S] [Module k S]
    (T : Table k Q P B S)

def socle : Submodule k T.R where
  carrier := {x | ∀ y ∈ maximalIdeal T.R, x*y = 0}
  zero_mem' := by intro y _; exact zero_mul _
  add_mem' := by
    intro x z hx hz y hy
    rw [add_mul,hx y hy,hz y hy,zero_add]
  smul_mem' := by
    intro c x hx y hy
    rw [smul_mul_assoc, hx y hy, smul_zero]

theorem mem_socle (x : T.R) :
    x ∈ T.socle ↔ ∀ y ∈ maximalIdeal T.R, x*y = 0 := Iff.rfl

theorem axis_mem_max (q : Q) (p : P) (b : B) (s : S) :
    T.axis q p b s ∈ maximalIdeal T.R := (T.mem_max _).mpr rfl

theorem socle_contains : LinearMap.range T.topLayer ≤ T.socle := by
  rintro _ ⟨s,rfl⟩ y hy
  rw [mul_comm]
  exact T.top_zero hy s

theorem extract_s {q : Q} {p : P} {b : B} {s : S}
    (h : T.axis q p b s = 0) : s = 0 :=
  congrArg (fun z : T.R => (T.asLayers z).2.2.2.2) h

structure Perfect : Prop where
  left : ∀ q, (∀ b, T.qb q b = 0) → q = 0
  right : ∀ b, (∀ q, T.qb q b = 0) → b = 0
  middle : ∀ p, (∀ r, T.pp p r = 0) → p = 0

theorem socle_eq [Nontrivial S] (hp : T.Perfect) :
    T.socle = LinearMap.range T.topLayer := by
  refine le_antisymm ?_ (T.socle_contains)
  intro x hx
  rw [T.mem_socle] at hx
  obtain ⟨s₀,hs₀⟩ := exists_ne (0 : S)
  have h : x * T.topLayer s₀ = 0 := hx _ (T.axis_mem_max 0 0 0 s₀)
  rw [T.top_action] at h
  have ha := (smul_eq_zero.mp (T.top_inj (h.trans (map_zero T.topLayer).symm))).resolve_right hs₀
  obtain ⟨q,p,b,s,rfl⟩ := T.as_axis x ha
  have hq : q = 0 := by
    apply hp.left
    intro c
    have hh := hx _ (T.axis_mem_max 0 0 c 0)
    rw [axis_mul] at hh
    simpa using T.extract_s hh
  subst q
  have hP : p = 0 := by
    apply hp.middle
    intro r
    have hh := hx _ (T.axis_mem_max 0 r 0 0)
    rw [axis_mul] at hh
    simpa using T.extract_s hh
  subst p
  have hB : b = 0 := by
    apply hp.right
    intro u
    have hh := hx _ (T.axis_mem_max u 0 0 0)
    rw [axis_mul] at hh
    simpa using T.extract_s hh
  subst b
  exact ⟨s,rfl⟩

theorem socle_dim [Nontrivial S] (hp : T.Perfect) : finrank k T.socle = finrank k S := by
  rw [T.socle_eq hp, LinearMap.finrank_range_of_inj T.top_inj]

end Ext12.Table
