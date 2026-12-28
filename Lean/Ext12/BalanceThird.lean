module

public import Ext12.BalanceTriple

/-!
# Degree-three bound

The first coordinate of the recording map sees the quadratic component. The
second records ordered values on one representative of each unordered basis
triple. It is linear on *all* inputs. Symmetry is used only after the first
coordinate has vanished. This implements the two-step dimension argument by
one injective map, with no exactness assumptions on filtrations.
-/

@[expose] public noncomputable section

namespace Ext12.Balance

open Module

variable {k X U T P H J ι : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup U] [Module k U]
  [AddCommGroup T] [Module k T] [AddCommGroup P] [Module k P]

/-- The two components of a functional on the middle layer. -/
structure ThirdProbes (p : T →ₗ[k] X) (μ : T →ₗ[k] T →ₗ[k] P) where
  A : Dual k P →ₗ[k] Form2 k X
  B : Dual k P →ₗ[k] Form2 k (Dual k X)
  symm : ∀ ℓ x y, A ℓ x y = A ℓ y x
  lift : Function.Surjective p
  pure : ∀ φ : Dual k X, ∃ q : T, ∀ (ℓ : Dual k P) (a : T),
    ℓ (μ q a) = φ (p a) * B ℓ φ φ
  mixed : ∀ ℓ, (∀ φ, B ℓ φ φ = 0) → ∀ q a, ℓ (μ q a) = A ℓ (p q) (p a)

/-- The probes follow from testing by pure cubes and the span of pure
squares. In this construction the square map has a bilinear polarization. -/
def probesOfSquares
    (p : T →ₗ[k] X) (μ : T →ₗ[k] T →ₗ[k] P)
    (s : X →ₗ[k] T) (hs : ∀ x, p (s x) = x)
    (hcomm : ∀ x y, μ x y = μ y x)
    (sq : Dual k X →ₗ[k] Dual k X →ₗ[k] P)
    (hpure : ∀ φ, ∃ q, ∀ a, μ q a = φ (p a) • sq φ φ)
    (hspan : ∀ q a, μ q a - μ (s (p q)) (s (p a)) ∈
      Submodule.span k (Set.range (fun φ => sq φ φ))) :
    ThirdProbes p μ where
  A :=
    { toFun ℓ := (μ.compl₁₂ s s).compr₂ ℓ
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  B :=
    { toFun ℓ := sq.compr₂ ℓ
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  symm ℓ x y := congrArg ℓ (hcomm (s x) (s y))
  lift x := ⟨s x, hs x⟩
  pure φ := by
    obtain ⟨q, hq⟩ := hpure φ
    refine ⟨q, ?_⟩
    intro ℓ a
    change ℓ (μ q a) = φ (p a) * ℓ (sq φ φ)
    rw [hq a, map_smul, smul_eq_mul]
  mixed ℓ h q a := by
    have hle : Submodule.span k (Set.range (fun φ => sq φ φ)) ≤ LinearMap.ker ℓ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ, rfl⟩
      exact h φ
    have hz := LinearMap.mem_ker.mp (hle (hspan q a))
    rw [map_sub, sub_eq_zero] at hz
    exact hz

variable {p : T →ₗ[k] X} {μ : T →ₗ[k] T →ₗ[k] P}

/-- The two entries for one block and one ordered pair of slots. -/
def thirdCode (d : ThirdProbes p μ) (e : Basis ι k X)
    (a : X) (δ : Dual k X) (σ : H → X →ₗ[k] U)
    (L R : H → U →ₗ[k] Dual k P) (i l : H) :
    Dual k (Dual k X) × (Sym ι 3 → k) :=
  (qprobe a δ (d.B (R l (σ i a))),
    tripleCode e ((d.A.comp (L i)).comp (σ l)))

variable [Fintype H]

/-- The identity after separating the blocks, now allowing every q in T. -/
def thirdEq (μ : T →ₗ[k] T →ₗ[k] P)
    (u : H → U →ₗ[k] T) (L R : H → U →ₗ[k] Dual k P) : Prop :=
  ∀ q v w, ∑ i, L i w (μ q (u i v)) = ∑ l, R l v (μ q (u l w))

theorem third_local [DecidableEq H] (d : ThirdProbes p μ) (e : Basis ι k X)
    {a : X} {δ : Dual k X} (hδ : δ a = 1) (h2 : (2 : k) ≠ 0)
    (u : H → U →ₗ[k] T) (σ : H → X →ₗ[k] U)
    (hσ : ∀ i r y, p (u r (σ i y)) = if r = i then y else 0)
    (L R : H → U →ₗ[k] Dual k P) (h : thirdEq μ u L R)
    (hz : ∀ i l, thirdCode d e a δ σ L R i l = 0) :
    ∀ i w q z, L i w (μ q z) = 0 := by
  let x := fun i => p.comp (u i)
  let BL := fun i => d.B.comp (L i)
  let BR := fun i => d.B.comp (R i)
  have hB (v w : U) (φ : Dual k X) :
      ∑ i, φ (x i v) * BL i w φ φ = ∑ l, φ (x l w) * BR l v φ φ := by
    obtain ⟨q, hq⟩ := d.pure φ
    have he := h q v w
    simp only [hq] at he
    exact he
  obtain ⟨hBL, hBR⟩ := quadratic_kernel h2 x hδ σ hσ BL BR hB
    (fun i l => congrArg Prod.fst (hz i l))
  let AL := fun i => d.A.comp (L i)
  let AR := fun i => d.A.comp (R i)
  have hA (v w : U) (z : X) :
      ∑ i, AL i w z (x i v) = ∑ l, AR l v z (x l w) := by
    obtain ⟨q, rfl⟩ := d.lift z
    have he := h q v w
    simp only [fun i => d.mixed (L i w) (hBL i w),
      fun l => d.mixed (R l v) (hBR l v)] at he
    exact he
  have hc (i l : H) : (AL i).comp (σ l) = 0 := by
    have hsym := cubic_symmetric x σ hσ AL AR hA
      (fun j w => d.symm (L j w)) (fun j v => d.symm (R j v)) i l
    exact tripleCode_zero e hsym (congrArg Prod.snd (hz i l))
  intro i w q z
  rw [d.mixed (L i w) (hBL i w)]
  exact cubic_kernel x σ hσ AL AR hA hc i w (p q) (p z)

section

variable {S : Type*} [AddCommGroup S] [Module k S]

omit [Fintype H] in
/-- The joint extraction over all blocks. -/
def thirdEncoder (d : ThirdProbes p μ) (e : Basis ι k X)
    (a : X) (δ : Dual k X) (σ : J → H → X →ₗ[k] U)
    (L R : S →ₗ[k] (J → H → U →ₗ[k] Dual k P)) :
    S →ₗ[k] (J → H → H → Dual k (Dual k X) × (Sym ι 3 → k)) where
  toFun t j i l := thirdCode d e a δ (σ j) (L t j) (R t j) i l
  map_add' t w := by
    funext j i l
    apply Prod.ext
    · simp only [thirdCode, map_add, Pi.add_apply, LinearMap.add_apply, Prod.fst_add]
    · have ha : (d.A.comp (L (t + w) j i)).comp (σ j l) =
          (d.A.comp (L t j i)).comp (σ j l) + (d.A.comp (L w j i)).comp (σ j l) := by
        ext x y z
        simp only [LinearMap.comp_apply, map_add, Pi.add_apply, LinearMap.add_apply]
      simp only [thirdCode, Pi.add_apply, Prod.snd_add]
      rw [ha, map_add]
  map_smul' r t := by
    funext j i l
    apply Prod.ext
    · simp only [thirdCode, map_smul, Pi.smul_apply, LinearMap.smul_apply, Prod.smul_fst,
        RingHom.id_apply]
    · have ha : (d.A.comp (L (r • t) j i)).comp (σ j l) =
          r • (d.A.comp (L t j i)).comp (σ j l) := by
        ext x y z
        simp only [LinearMap.comp_apply, map_smul, Pi.smul_apply, LinearMap.smul_apply]
      simp only [thirdCode, Pi.smul_apply, Prod.smul_snd, RingHom.id_apply]
      rw [ha, map_smul]

/-- The finrank of the image of every jointly determined balanced family is
bounded by the number of unrestricted entries of the recording map. -/
theorem third_bound [Fintype J] [Nontrivial X] [Module.Finite k X]
    (d : ThirdProbes p μ) (h2 : (2 : k) ≠ 0)
    (u : J → H → U →ₗ[k] T)
    (hx : ∀ j, Function.Surjective (LinearMap.pi (fun i => p.comp (u j i))))
    (L R : S →ₗ[k] (J → H → U →ₗ[k] Dual k P))
    (h : ∀ s j, thirdEq μ (u j) (L s j) (R s j))
    (hdet : ∀ s, (∀ j i w q z, L s j i w (μ q z) = 0) → s = 0) :
    finrank k S ≤ Fintype.card J * (Fintype.card H * (Fintype.card H *
      (finrank k X + (finrank k X + 2).choose 3))) := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : X)
  obtain ⟨δ, hδ⟩ := Module.Projective.exists_dual_eq_one k ha
  choose σ hσ using fun j => slot_sections (fun i => p.comp (u j i)) (hx j)
  let e := Module.finBasis k X
  let enc := thirdEncoder d e a δ σ L R
  have hi : Function.Injective enc := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    apply hdet
    intro j
    apply third_local d e hδ h2 (u j) (σ j) (hσ j) (L s j) (R s j) (h s j)
    intro i l
    exact congrFun (congrFun (congrFun hs j) i) l
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  have hs : finrank k X + 3 - 1 = finrank k X + 2 := by omega
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_prod, Subspace.dual_finrank_eq, Sym.card_sym_eq_choose,
    Module.finrank_self, mul_one, Fintype.card_fin, hs] using hr

end

end Ext12.Balance
