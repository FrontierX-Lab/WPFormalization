import Papers.WP.Proof.Local.OuterSignedCarrierWP.CataloguePartition
import Papers.WP.Proof.Local.CarrierWindowCounting.Physical
import Papers.WP.Proof.Local.CarrierCounting.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PhysicalCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCount
open WP.V5.Stage1.BoundedCarrierCount WP.V5.Stage1.CarrierWindowCount
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A) {g n : ℕ}
  (W : ℝ) (beta : ∀X : G.Moduli g n (fun _=>0),
    Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (M : ℕ) (X : G.Moduli g n (fun _=>0))

/-- Every ACTUAL ordered cut occurs once in the numerical isoclass
catalogue. The original root cardinal is counted on ITS OWN descriptor.
No isomorphism cardinal, orbitMem, class-count or expectation field. -/
theorem actual_window_count_catalogue (r : ℕ) :
    (∑'sigma : Window (A.model g n X) r W,
      ((eligibleRoots (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) M).card : ℝ≥0∞)) =
      ∑o : T.Orbit g n r, actualOrderedRootCount A hcA (T.cut o) W beta M X := by
  simpa only [actualOrderedRootCount] using
    WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X (beta X)
      (fun sigma : Window (A.model g n X) r W =>
        ((eligibleRoots (descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) (beta X) sigma) M).card : ℝ≥0∞))

/-- ORIGINAL physical area/perimeter-bounded carrier count <= a FINITE
inverse-r! sum of actual same-G numerical class root counts. The two prior
bijections/classifications are consumed, never assumed as new result data. -/
theorem actual_physical_count_le_catalogue (Amax : ℝ)
    (SP : SupportingPieceClassics (A.model g n X) (hcA g n X)) :
    (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) SP Amax W) : ℝ≥0∞) ≤
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          actualOrderedRootCount A hcA (T.cut o) W beta
            (WP.V5.Stage1.JointTopology.eulerCap Amax) X := by
  apply (physical_carrier_count_le_ordered_window_count (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface) (beta X) SP Amax W).trans_eq
  apply Finset.sum_congr rfl
  intro r _hr
  rw [actual_window_count_catalogue A T hcA W beta _ X r]

end WP.V5.Stage1.PhysicalCount
