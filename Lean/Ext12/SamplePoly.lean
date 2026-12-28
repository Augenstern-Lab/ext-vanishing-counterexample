module

public import Ext12.ThirdSystem
public import Ext12.XRank

/-! A bounded polynomial matrix for all products of one column of
the extra variables with the two columns specified by a basis pair. -/
@[expose] public noncomputable section
namespace Ext12.Explicit.Tests
open Columns Five Incidence Digits MvPolynomial Module Function LinearMap Balance

abbrev E := Blocks → Perazzo.T ℚ Vars
abbrev P := Perazzo.P ℚ Vars
abbrev Z := Blocks → Bool → P × P
abbrev Eta := Y ℚ →ₗ[ℚ] E

def output : Z →ₗ[ℚ] (Out → ℚ) where
  toFun z o := (if o.2.2.1 then (z o.1 o.2.1).2 else (z o.1 o.2.1).1) o.2.2.2
  map_add' z w := by funext ⟨j,h,b,p⟩; cases b <;> rfl
  map_smul' c z := by funext ⟨j,h,b,p⟩; cases b <;> rfl

theorem output_inj : Injective output := by
  intro z w he
  funext j h
  exact Prod.ext (funext fun p => congrFun he (j,h,false,p))
    (funext fun p => congrFun he (j,h,true,p))

def localPoly (a b : Atom64 → ℕ) (r : Bool × Sym Vars 2) : Poly :=
  if r.1 then
    (∑ i : Vars, X (a (.inl i)) * X (b (.inr (i ::ₛ r.2)))) +
    (∑ i : Vars, X (b (.inl i)) * X (a (.inr (i ::ₛ r.2))))
  else
    ∑ i : Vars, ∑ j : Vars, if pair i j = r.2 then X (a (.inl i)) * X (b (.inl j)) else 0

theorem local_good (a b : Atom64 → ℕ) (r : Bool × Sym Vars 2) :
    Good (localPoly a b r) (10^41) := by
  unfold localPoly
  split
  · have h := good_add
      (good_sum (fun i : Vars => term (a (.inl i)) (b (.inr (i ::ₛ r.2)))))
      (good_sum (fun i : Vars => term (b (.inl i)) (a (.inr (i ::ₛ r.2)))))
    exact ⟨h.1,h.2.trans (by rw [Fintype.card_fin]; decide)⟩
  · have h (i j : Vars) : Good
        (if pair i j = r.2 then X (a (.inl i)) * X (b (.inl j)) else 0) 1 := by
      split
      · exact term _ _
      · exact blank
    have ht := good_sum fun i => good_sum (h i)
    exact ⟨ht.1,ht.2.trans (by rw [Fintype.card_fin]; decide)⟩

theorem local_eval (φ : Poly →+* ℚ) (a b : Atom64 → ℕ) (r : Bool × Sym Vars 2) :
    φ (localPoly a b r) =
    Perazzo.mu (fun i => φ (X (a i))) (fun i => φ (X (b i))) r := by
  obtain ⟨h,p⟩ := r
  cases h <;> simp [localPoly,Perazzo.mu,Perazzo.muFun,Perazzo.lin,Perazzo.cub,
    contract,product,map_sum,Finset.mul_sum,apply_ite]

def samplePoly (v w : Cols) : Matrix Out Extras Poly := Matrix.of fun o y =>
  localPoly (idxY o.1 y) (idxU o.1 (if o.2.2.1 then w else v) o.2.1) o.2.2.2

abbrev Inputs := Blocks → Bool → U ℚ →ₗ[ℚ] Perazzo.T ℚ Vars
def smp (u : Inputs) (v w : Cols) : E →ₗ[ℚ] Z :=
  samples Perazzo.mu u (vec v) (vec w)

def eta : Eta := LinearMap.pi D.eta

structure Witness (u : Inputs) (φ : Poly →+* ℚ) (η : Eta) : Prop where
  hy : ∀ j y z, φ (X (idxY j y z)) = η (Pi.single y 1) j z
  hu : ∀ j v h z, φ (X (idxU j v h z)) = u j h (vec v) z

theorem generic_witness (x : ℕ → ℚ) (φ : Poly →+* ℚ) (he : ∀ i, φ (X i) = x i) :
    Witness (params x).u φ (LinearMap.pi (params x).eta) where
  hy j y z := by rw [LinearMap.pi_apply,extra_entry,he]
  hu j v h z := by rw [vec,input_entry,he]

theorem powers_witness : Witness D.u (point M) eta :=
  generic_witness _ _ powers_eq

def values (η : Eta) (r : Extras × Addr) := η (Pi.single r.1 1) r.2.1 r.2.2
def choose (η : Eta) := eval₂Hom (Int.castRingHom ℚ)
  (Function.extend addrY (values η) powers)

theorem disjoint (j : Blocks) (v : Cols) (h : Bool) (z : Atom64) :
    idxU j v h z ∉ Set.range addrY := by
  rintro ⟨⟨w,l,b⟩,he⟩
  have hu := pos_lt z
  have hh : h.toNat < 2 := by cases h <;> decide
  simp only [addrY,idxU,idxY,nu] at he
  omega

theorem choice_witness (η : Eta) : Witness D.u (choose η) η where
  hy j y z := by
    change choose η (X (addrY (y,j,z))) = _
    rw [choose,eval₂Hom_X',injY.extend_apply]
    rfl
  hu j v h z := by
    rw [choose,eval₂Hom_X',Function.extend_apply' _ _ _ (disjoint j v h z)]
    exact (input_entry powers j h v z).symm

theorem columns {u : Inputs} {φ : Poly →+* ℚ} {η : Eta} (h : Witness u φ η) (v w : Cols) (y : Extras) :
    ((samplePoly v w).map φ).col y = output (smp u v w (η (Pi.single y 1))) := by
  funext o
  change φ (samplePoly v w o y) = _
  rw [samplePoly,Matrix.of_apply,local_eval]
  simp only [h.hy,h.hu]
  obtain ⟨j,m,b,p⟩ := o
  cases b <;> rfl

end Ext12.Explicit.Tests
