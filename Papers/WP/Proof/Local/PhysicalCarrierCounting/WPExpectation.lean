import Papers.WP.Proof.Local.PhysicalCarrierCounting.Catalogue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PhysicalCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n : ℕ} (hg : WP.Stable g n)
  (beta : ∀X : G.Moduli g n (fun _=>0),
    Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (hLabels : SourceLabelsAgree A hcA beta W0 hg)
  (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))

include W0 S0 hg beta hLabels h11 h20 in
/-- TRUE WP upper bound for the ORIGINAL geometrically bounded physical
carrier count. Every class is counted once, every actual eligible root is
retained, the r! and orientation index remain literal, and all inner factors
are the SAME G physical volumes/positiveLengthMeasure/Jacobian. No WP count
or integration conclusion is a new hypothesis or Source field. -/
theorem actual_physical_count_wp_le_catalogue (Amax W : ℝ)
    (SP : ∀X : G.Moduli g n (fun _=>0),
      SupportingPieceClassics (A.model g n X) (hcA g n X)) :
    (∫⁻X, (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) Amax W) : ℝ≥0∞)
      ∂G.wpMeasure g n (fun _=>0)) ≤
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
              (((eligibleRoots (T.cut o) (WP.V5.Stage1.JointTopology.eulerCap Amax)).card : ℝ≥0∞) *
                ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
                  ((T.cut o).boundaryLengths x.val c))) *
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  let M := WP.V5.Stage1.JointTopology.eulerCap Amax
  have each (r : ℕ) (o : T.Orbit g n r) :=
    actual_ordered_root_count_wp_integral A hcA W0 S0 (T.cut o) W beta (T.cut_stable o) M hg
      hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
  have hLaw (r : ℕ) :
      Measurable (fun X => ∑o : T.Orbit g n r,actualOrderedRootCount A hcA (T.cut o) W beta M X) ∧
      (∫⁻X, (∑o : T.Orbit g n r,actualOrderedRootCount A hcA (T.cut o) W beta M X)
        ∂G.wpMeasure g n (fun _=>0)) =
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞) *
              ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
                ((T.cut o).boundaryLengths x.val c))) *
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
    constructor
    · exact Finset.measurable_sum _ (fun o _ => (each r o).1)
    · rw [lintegral_finsetSum _ (fun o _ => (each r o).1)]
      apply Finset.sum_congr rfl
      intro o _ho
      exact (each r o).2
  calc
    _ ≤ ∫⁻X, ∑r∈Finset.range (M+3),(r.factorial : ℝ≥0∞)⁻¹ *
        ∑o : T.Orbit g n r,actualOrderedRootCount A hcA (T.cut o) W beta M X
          ∂G.wpMeasure g n (fun _=>0) :=
      lintegral_mono (fun X => actual_physical_count_le_catalogue A T hcA W beta X Amax (SP X))
    _ = _ := by
      rw [lintegral_finsetSum _ (fun r _ => (hLaw r).1.const_mul _)]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [lintegral_const_mul _ (hLaw r).1,(hLaw r).2]

end WP.V5.Stage1.PhysicalCount
