module

public import Ext12.Rays

/-! The actual third-layer obstruction and its sign dimensions. -/
@[expose] public noncomputable section
namespace Ext12.Character
open LinearMap Module Function

variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable (f : V →ₗ[k] W) (s : V →ₗ[k] V) (t : W →ₗ[k] W)
  (h : ∀ v, f (s v) = t (f v))

abbrev Coker := W ⧸ range f
abbrev project : W →ₗ[k] Coker f := (range f).mkQ

theorem coker_size [FiniteDimensional k V] [FiniteDimensional k W] (hi : Injective f) :
    finrank k (Coker f) + finrank k V = finrank k W := by
  simpa only [finrank_range_of_inj hi] using (Submodule.finrank_quotient_add_finrank (range f))

def onQuot : Coker f →ₗ[k] Coker f :=
  (range f).mapQ (range f) t (by rintro _ ⟨v,rfl⟩; exact ⟨s v,h v⟩)

theorem onQuot_sq (ht : Involutive t) : Involutive (onQuot f s t h) := by
  intro w
  obtain ⟨x,rfl⟩ := (range f).mkQ_surjective w
  exact congrArg (range f).mkQ (ht x)

theorem quotient_trace [FiniteDimensional k V] [FiniteDimensional k W] (hf : Injective f) :
    trace k _ (onQuot f s t h) = trace k W t - trace k V s := by
  let q := (range f).mkQ
  let d : V →ₗ[k] ker q := f.codRestrict _ (by
    intro x
    rw [show ker q = range f from Submodule.ker_mkQ _]
    exact ⟨x,rfl⟩)
  have hd : Bijective d := by
    constructor
    · exact fun _ _ hx => hf (congrArg Subtype.val hx)
    · intro x
      have hx : x.val ∈ range f := (Submodule.Quotient.mk_eq_zero (range f)).mp (mem_ker.mp x.property)
      obtain ⟨v,hv⟩ := hx
      exact ⟨v,Subtype.ext hv⟩
  have hq (x : W) : q (t x) = onQuot f s t h (q x) := rfl
  have e := traces (s:=s) (t:=onKer q t _ hq) (LinearEquiv.ofBijective d hd)
    (fun v => Subtype.ext (h v))
  rw [kernel_trace _ _ _ _ (range f).mkQ_surjective] at e
  exact (eq_sub_iff_add_eq.mpr (by rw [e]; abel))


variable {L N Z : Type} [AddCommGroup L] [Module k L] [AddCommGroup N] [Module k N]
    [AddCommGroup Z] [Module k Z]

include h in
/-- Construct the correction without a choice of invariant direct summand.
All assumptions concern the original spaces and the two images in W. -/
theorem splice [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k N] (hf : Injective f) (ht : Involutive t)
    (hdv : finrank k V = 11547648) (hdw : finrank k W = 12249657)
    (hsv : trace k V s = 5773824) (htw : trace k W t = 5250987)
    (i : N →ₗ[k] Z) (hi : Injective i) (a : N →ₗ[k] N) (b : Z →ₗ[k] Z)
    (ha : Involutive a) (hb : Involutive b) (hia : ∀ n, b (i n) = i (a n))
    (hp : finrank k (Correction.plus a) = 89586)
    (hm : finrank k (Correction.minus a) = 612423)
    (j : L →ₗ[k] W) (c : L →ₗ[k] L) (hc : Involutive c) (hjc : ∀ l, j (c l) = t (j l))
    (cover : ∀ w, ∃ l v, w = j l + f v) :
    ∃ g : Z →ₗ[k] L, (∀ z, g (b z) = c (g z)) ∧ ∀ w, ∃ n v, w = j (g (i n)) + f v := by
  let q := (range f).mkQ
  let u := onQuot f s t h
  have hu : Involutive u := onQuot_sq f s t h ht
  have hd : finrank k (Coker f) = 89586 + 612423 := by
    have e := coker_size f hf
    rw [hdv,hdw] at e
    omega
  have htr : trace k _ u = ((89586 : ℕ) : k) - ((612423 : ℕ) : k) := by
    rw [show trace k _ u = _ from quotient_trace f s t h hf,htw,hsv]
    norm_num
  obtain ⟨p,m⟩ := sign_sizes u hu hd htr
  obtain ⟨e,he,_⟩ := Correction.equivariant_equiv a u ha hu two_ne_zero
    (LinearEquiv.ofFinrankEq _ _ (hp.trans p.symm))
    (LinearEquiv.ofFinrankEq _ _ (hm.trans m.symm))
  have hqj : Surjective (q.comp j) := by
    intro z
    obtain ⟨w,rfl⟩ := (range f).mkQ_surjective z
    obtain ⟨l,v,rfl⟩ := cover w
    have hh : q (f v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
    exact ⟨l, by change q (j l) = q (j l + f v); rw [map_add,hh,add_zero]⟩
  have hj : ∀ l, (q.comp j) (c l) = u ((q.comp j) l) := by
    intro l
    change q (j (c l)) = q (t (j l))
    rw [hjc]
  obtain ⟨g,hg,hs⟩ := Correction.lift_invariant a u b c hb hc two_ne_zero
    i hi (q.comp j) hqj hia hj e.toLinearMap he
  refine ⟨g,hg,?_⟩
  intro w
  obtain ⟨n,hn⟩ := e.surjective (q w)
  have hx : q (w - j (g (i n))) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ((hs n).trans hn).symm
  have hx' : w - j (g (i n)) ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨v,hv⟩ := hx'
  exact ⟨n,v,by rw [hv,add_sub_cancel]⟩
end Ext12.Character
