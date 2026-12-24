import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceZeroPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCompleteBoundedPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Geometry.ActualParabolicClassTransport

/-! The quantitative cut of the complete zero slice belongs to the
actual marking and reads its original represented physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel CompleteFiniteType FiniteCut ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicCusps
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Stage1.DisjointCarriers (original_lift_area_ne_top
  original_convexCoreArea_eq_lift_canonicalArea original_marked_convexCoreArea_toReal)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {B : HyperbolicCurveGeometry.{u, v, w} G} {U : AmbientRealization B}
  {hc : CompleteAmbient U} {SB : SourceBundle U hc}
  {g n : ℕ} {st : WP.Stable g n} (T : ClassicalWPTypeSource SB g n st)

/-- Every actual complete marked representation admits one full reference
cut whose original represented geodesics have uniformly bounded lengths. -/
theorem actual_zero_marked_uniform_pants_cut
    (l : SL2Lift (Deck T.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (ρ : BorderedWP.MarkedRepresentation T.referencePeripheral (fun _ => 0)) :
    let r := pantsDimension g n
    let A := 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)
    ∃ a : Fin r → PSLAxis T.reference.val, IsSimpleCut T.reference.val a ∧
      ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ (8 : ℝ)^r *
        (A + max 0 (max (2 * (A + 1)) (2 * Real.arcosh (2 + A / (2 * Real.pi))))) :=
  actual_reference_zero_marked_uniform_pants_cut T.pants st l ρ

end WP.V5.GenuineChildCut
