module

public import Ext12.Corners

/-! The actual row-column intersection for the entire family. Its filtration
splits as a vector space, independently of the cubic correction. -/

@[expose] public noncomputable section
namespace Ext12.Columns
open Module LinearMap Function
variable {k U Y J S : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] [Fintype J] [Fintype S] [DecidableEq S]

abbrev Third (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] := LinearMap.ker (constrain (k:=k) (X:=Q U Y) (V:=C k U Y) (ctest k U Y))

abbrev Fourth (k : Type) [Field k] := LinearMap.ker (constrain (k:=k) (X:=k) (V:=W k) (wtest k))

abbrev Target (k J S U Y : Type) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup Y] [Module k Y] :=
  Corners k J S × Third k U Y × Fourth k

theorem prodRank {X V : Type} [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    [FiniteDimensional k X] [FiniteDimensional k V] :
    finrank k (X × V) = finrank k X + finrank k V := finrank_prod

namespace Params
variable (D : Data k J S U Y) (A : Pairing k U Y)

theorem rtests (z : D.Jt A) (i : I) : D.conditions A (z.val i) :=
  (D.memK A _).mp (z.property.1 i)

theorem ctests (z : D.Jt A) (j : I) : D.conditions A (fun i => z.val i j) :=
  (D.memK A _).mp (z.property.2 j)

def second (z : D.Jt A) : Mat (Pts k J S) :=
  fun i j => ((D.tbl A).asLayers (z.val i j)).2.2.1

def third (z : D.Jt A) : Third k U Y :=
  ⟨fun i j => ((D.tbl A).asLayers (z.val i j)).2.2.2.1, (constrain_iff _ _).mpr
    ⟨fun i => (D.rtests A z i).2.2.2.1, fun j => (D.ctests A z j).2.2.2.1⟩⟩

def fourth (z : D.Jt A) : Fourth k :=
  ⟨fun i j => ((D.tbl A).asLayers (z.val i j)).2.2.2.2, (constrain_iff _ _).mpr
    ⟨fun i => (D.rtests A z i).2.2.2.2, fun j => (D.ctests A z j).2.2.2.2⟩⟩

def encode : D.Jt A →ₗ[k] Target k J S U Y where
  toFun z := (corners (D.second A z), D.third A z, D.fourth A z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def decode (w : Target k J S U Y) : D.Jt A :=
  ⟨fun i j => (D.tbl A).axis 0 (D.complete w.1 i j) (w.2.1.val i j) (w.2.2.val i j), by
    have h3 := (constrain_iff _ _).mp w.2.1.property
    have h4 := (constrain_iff _ _).mp w.2.2.property
    constructor
    · intro i
      apply (D.memK A _).mpr
      exact ⟨fun _ => rfl, (LinearMap.range (diag k U Y)).zero_mem,
        D.complete_rows _ i, h3.1 i, h4.1 i⟩
    · intro j
      apply (D.memK A _).mpr
      exact ⟨fun _ => rfl, (LinearMap.range (diag k U Y)).zero_mem,
        D.complete_cols _ j, h3.2 j, h4.2 j⟩⟩

theorem encode_decode (w : Target k J S U Y) : D.encode A (D.decode A w) = w :=
  Prod.ext (D.corners_complete w.1) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

theorem decode_encode (z : D.Jt A) : D.decode A (D.encode A z) = z := by
  have hz := no_first (k:=k) (fun i j => ((D.tbl A).asLayers (z.val i j)).2.1)
    (fun i => (D.rtests A z i).2.1) (fun j => (D.ctests A z j).2.1)
  have hc := D.complete_corners (D.second A z)
    (fun i => (D.rtests A z i).2.2.1) (fun j => (D.ctests A z j).2.2.1)
  apply Subtype.ext
  funext i j
  apply (D.tbl A).asLayers.injective
  exact Prod.ext ((D.rtests A z i).1 j).symm
    (Prod.ext (congrFun (congrFun hz i) j).symm
      (Prod.ext (congrFun (congrFun hc i) j) rfl))

def split : D.Jt A ≃ₗ[k] Target k J S U Y :=
  LinearEquiv.ofBijective (D.encode A)
    ⟨(show LeftInverse (D.decode A) (D.encode A) from D.decode_encode A).injective,
     (show RightInverse (D.decode A) (D.encode A) from D.encode_decode A).surjective⟩

theorem intersection_dimension [FiniteDimensional k U] [FiniteDimensional k Y]
    (hu : finrank k U = 1323) (hy : finrank k Y = 579915)
    (hj : Fintype.card J = 63) (hs : Fintype.card S = 64) :
    finrank k (D.Jt A) = 13297998 := by
  rw [(D.split A).finrank_eq]
  refine (prodRank (k:=k) (X:=Corners k J S) (V:=↥(Third k U Y) × ↥(Fourth k))).trans ?_
  rw [prodRank (k:=k) (X:=↥(Third k U Y)) (V:=↥(Fourth k))]
  exact congrArg₂ (· + ·) (dim₂ (k:=k) hj hs) (congrArg₂ (· + ·) (dim₃ hu hy) (dim₄ (k:=k)))

end Params
end Ext12.Columns
