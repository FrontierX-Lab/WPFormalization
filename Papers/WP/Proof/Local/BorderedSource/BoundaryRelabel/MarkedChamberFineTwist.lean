import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberNonseparatingTwist

/-! A transported internal child cuff has the actual real FN covariance
in either type of local cut, using its original stable letter when present. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource WP.V5.Local.Statements

/-- Real ambient twists restrict to the exact real twist on the internal
child cuff once its actual shore maps and primitive word are identified. -/
theorem original_marked_chamber_internal_twist_coordinate
    {R S : CofiniteSurfaceGroup} {n g m h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    {L : Fin n → ℝ} {M : Fin m → ℝ}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h m))
    (J : Deck S.val →* Deck R.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hDeck : J (E.axis j).deck = (D.axis i).deck^s) (flip : Bool)
    (hLeft : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).left,
      J d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).right,
      J d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    (hTransport : ∀ d : Deck S.val,
      (fun z : ℍ => (d : PSL2) • z) '' componentRegion (E.axis j) (E.sides j).left =
        componentRegion (E.axis j) (E.sides j).right →
      (fun z : ℍ => (J d : PSL2) • z) ''
          componentRegion (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) =
        componentRegion (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    (C : BorderedWP.ClassicalFNCoordinates E M)
    (rho tau : BorderedWP.MarkedRepresentation P L)
    (u v : BorderedWP.MarkedRepresentation Q M)
    (hu : u.val = restrictMarkedHolonomy J rho.val) (hv : v.val = restrictMarkedHolonomy J tau.val)
    (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    C.chart (BorderedWP.toMarkedClass v) =
      borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u))
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  obtain hSep | ⟨K,hK⟩ := E.presentation j
  · exact original_marked_chamber_signed_twist_coordinate D E i j J s hs hDeck flip hLeft hRight
      hSep C rho tau u v hu hv t ht
  let U := componentRegion (D.axis i) (D.sides i).left
  let V := componentRegion (D.axis i) (D.sides i).right
  let d := J K.stableLetter
  have hMove := hTransport K.stableLetter K.sideImage
  have hInv (a : Deck R.val) {U V : Set ℍ}
      (h : (fun z : ℍ => (a : PSL2) • z) '' U = V) :
      (fun z : ℍ => ((a⁻¹ : Deck R.val) : PSL2) • z) '' V = U := by
    rw [←h,Set.image_image]
    simp only [Subgroup.coe_inv,inv_smul_smul,Set.image_id']
  obtain hSep | ⟨A,_⟩ := D.presentation i
  · exfalso
    cases flip
    · exact hSep.1 d hMove
    · exact hSep.1 d⁻¹ (hInv d hMove)
  have hMatch : (if flip then A.stableLetter else A.stableLetter⁻¹) * d ∈
      componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) := by
    have hA : (fun z : ℍ => (A.stableLetter : PSL2) • z) '' U = V := A.sideImage
    cases flip
    · have hd : (fun z : ℍ => (d : PSL2) • z) '' U = V := hMove
      change (A.stableLetter⁻¹ * d) • U = U
      rw [mul_smul,show d • U = V from hd]
      exact hInv A.stableLetter hA
    · have hd : (fun z : ℍ => (d : PSL2) • z) '' V = U := hMove
      change (A.stableLetter * d) • V = V
      rw [mul_smul,show d • V = U from hd]
      exact hA
  exact original_marked_chamber_nonseparating_twist_coordinate D E i j A K hK J s hs hDeck flip
    hLeft hMatch C rho tau u v hu hv t ht

end WP.V5.BoundaryRelabelProposal
