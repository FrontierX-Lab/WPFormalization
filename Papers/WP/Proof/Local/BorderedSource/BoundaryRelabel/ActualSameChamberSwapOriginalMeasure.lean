import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameChamberSwap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BoundaryRelabelComposition

/-! A transposition of two original ends on the same actual pants
vertex gives the literal original measured moduli equivalence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.BorderedWP
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.V5.Stage1.CoherentLift

/-- The exact original WP and represented group statement for a
transposition of two boundary labels at one actual reference vertex. -/
theorem original_stable_boundary_transposition_same_pants
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W)
    (g n : ℕ) (hs : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n hs).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (i j : Fin n) (hij : i ≠ j) (k : Fin (pantsDimension g n))
    (hSame : let C := W.typeData g n hs
      let F := orderedCut l.group (actualReferencePantsCut C.reference l C.referencePeripheral C.pants).classes
      let β := peripheralCuspClassEquiv C.reference.val l C.referencePeripheral
      cuspVertex l.group F (β i) = cuspVertex l.group F (β j))
    (L : Fin n → ℝ) (hL : ∀ a, 0 ≤ L a) :
    BoundaryRelabelBetween W S g n hs L (L ∘ Equiv.swap i j) hL
      (fun a => hL (Equiv.swap i j a)) := by
  let C := W.typeData g n hs
  let T := (S.typeSource g n hs).family
  obtain ⟨r,hR⟩ := original_same_chamber_cusp_swap_marked_measure
    C.referencePeripheral l C.pants i j hij k hSame L (T.coordinates L hL)
    (T.coordinates (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a)))
  exact stable_boundary_relabel_of_marked_transport W S g n hs L hL (Equiv.swap i j) r hR

#print axioms original_stable_boundary_transposition_same_pants

end WP.V5.BoundaryRelabelProposal
