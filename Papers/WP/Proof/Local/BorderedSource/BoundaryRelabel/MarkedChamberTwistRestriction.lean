import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Local.BorderedWP.Coordinates

/-! The original chamber restriction intertwines the physical interior
twist and sends twists on exterior cuffs to PSL conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

private theorem physicalTwist_sides_of_markedChamber
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ A : SL(2,ℝ), SeparatingTwistRelation (D.sides i) rho.val tau.val A t := by
  obtain ⟨A,hSep | hNonsep⟩ := h
  · exact ⟨A,hSep.2⟩
  · obtain ⟨S,_,hS⟩ := hNonsep
    exact ⟨A,cut_side_readout_of_nonseparatingTwistRelation S rho.val tau.val A t hS⟩

/-- A peripheral word entirely on either actual side of the ambient
cuff has its exact physical length throughout that ambient twist. -/
theorem original_marked_chamber_side_length_under_physical_twist
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t) (d : Deck R.val)
    (hSide : d ∈ componentStabilizer (D.axis i) (D.sides i).left ∨
      d ∈ componentStabilizer (D.axis i) (D.sides i).right) :
    physicalLength (tau.val.hom d) = physicalLength (rho.val.hom d) := by
  obtain ⟨A,hA⟩ := physicalTwist_sides_of_markedChamber D i rho tau t h
  rcases hSide with hL | hR
  · exact congrArg physicalLength (hA.2.1 ⟨d,hL⟩)
  · rw [hA.2.2 ⟨d,hR⟩,physicalLength_conjugate]

/-- If the original chamber is on one side of an exterior cuff, its
restricted marked holonomy class is fixed by that genuine ambient twist. -/
theorem original_marked_chamber_spectator_twist_conjugate
    {R S : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (J : Deck S.val →* Deck R.val)
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t)
    (hSide : (∀ d, J d ∈ componentStabilizer (D.axis i) (D.sides i).left) ∨
      (∀ d, J d ∈ componentStabilizer (D.axis i) (D.sides i).right)) :
    RepresentationConjugate (restrictMarkedHolonomy J rho.val) (restrictMarkedHolonomy J tau.val) := by
  obtain ⟨A,hA⟩ := physicalTwist_sides_of_markedChamber D i rho tau t h
  rcases hSide with hL | hR
  · refine ⟨1,fun d => ?_⟩
    simpa only [restrictMarkedHolonomy,MonoidHom.comp_apply,inv_one,one_mul,mul_one] using hA.2.1 ⟨J d,hL d⟩
  · refine ⟨(physicalAxisTranslation A t)⁻¹,fun d => ?_⟩
    simpa only [restrictMarkedHolonomy,MonoidHom.comp_apply,inv_inv] using hA.2.2 ⟨J d,hR d⟩

/-- The same oriented interior cuff twist restricts to the literal local
physical twist on the exact original marked mixed slice. -/
theorem original_marked_chamber_restricts_interior_twist
    {R S : CofiniteSurfaceGroup} {n g b h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val b}
    {L : Fin n → ℝ} {M : Fin b → ℝ}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h b))
    (J : Deck S.val →* Deck R.val)
    (hDeck : J (E.axis j).deck = (D.axis i).deck)
    (hLeft : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).left,
      J d ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hRight : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).right,
      J d ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hSep : SeparatingPresentation.{0} (E.sides j))
    (rho tau : BorderedWP.MarkedRepresentation P L)
    (r s : BorderedWP.MarkedRepresentation Q M)
    (hr : r.val = restrictMarkedHolonomy J rho.val) (hs : s.val = restrictMarkedHolonomy J tau.val)
    (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    BorderedWP.PhysicalTwistRelation E j r s t := by
  obtain ⟨A,hA⟩ := physicalTwist_sides_of_markedChamber D i rho tau t ht
  refine ⟨A,Or.inl ⟨hSep,⟨?_,?_,?_⟩⟩⟩
  · rw [hr]
    change NormalizesImageAxis rho.val (J (E.axis j).deck) A
    rw [hDeck]
    exact hA.1
  · intro d
    rw [hr,hs]
    exact hA.2.1 ⟨J d.val,hLeft _ d.property⟩
  · intro d
    rw [hr,hs]
    exact hA.2.2 ⟨J d.val,hRight _ d.property⟩

#print axioms original_marked_chamber_side_length_under_physical_twist
#print axioms original_marked_chamber_spectator_twist_conjugate
#print axioms original_marked_chamber_restricts_interior_twist

end WP.V5.BoundaryRelabelProposal
