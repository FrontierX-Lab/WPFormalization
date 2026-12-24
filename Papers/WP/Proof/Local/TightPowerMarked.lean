import Papers.WP.Proof.Local.TightPowerSpectrum
import Papers.WP.Proof.Local.TightPowerDescent

/-! Finite length windows on the marked surface, including nonprimitive powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFill
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

theorem short_spectrum (ρ : MarkedRepresentation P L) :
    ShortSpectrum (BorderedWP.markedImage ρ) := by
  intro b
  apply (TightMinimum.positive_spectrum (toMarkedClass ρ) b).subset
  rintro x ⟨d,hd,rfl,hb⟩
  obtain ⟨a,rfl⟩ := (TightWords.deckEquiv ρ).surjective d
  exact ⟨referenceUnorientedWord a, (TightWords.physical ρ a).symm ▸ hd,
    TightWords.physical ρ a, hb⟩

end WP.V5.GenuineChildCut.TightFill
