import Papers.WP.Proof.Local.PhysicalCarrierCountSource.PositiveCompact
import Papers.WP.Proof.Local.PhysicalCarrierCounting.WPExpectation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.CountEnvelope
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
include T S0

/-- The literal full ordered-window sum is measurable, and its probability
mean equals the full same-G numerical catalogue. This does not assert Borel
measurability of an arbitrarily chosen supporting-piece creator. -/
theorem actual_catalogue_envelope_probability_integral
    {g n : ℕ} (hg : WP.Stable g n) (hn : 1≤n)
    (beta : ∀X : G.Moduli g n (fun _=>0),
      Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0)) (Amax W : ℝ)
 :
    Measurable (fun X : G.Moduli g n (fun _=>0) =>
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          actualOrderedRootCount A hcA (T.cut o) W beta
            (WP.V5.Stage1.JointTopology.eulerCap Amax) X) ∧
    (∫⁻X,(fun X : G.Moduli g n (fun _=>0) =>
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          actualOrderedRootCount A hcA (T.cut o) W beta
            (WP.V5.Stage1.JointTopology.eulerCap Amax) X) X ∂wpProbability G g n)=
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
              (((eligibleRoots (T.cut o) (WP.V5.Stage1.JointTopology.eulerCap Amax)).card : ℝ≥0∞)*
                ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
                  ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  let M := WP.V5.Stage1.JointTopology.eulerCap Amax
  let V : ℝ≥0∞ := ENNReal.ofReal (cuspVolume G g n)
  have hv : 0<cuspVolume G g n :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hg hn
  have hmass : G.wpMeasure g n (fun _=>0) univ=V :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hg (fun _=>le_rfl))).symm
  have hV : V≠0 := ENNReal.ofReal_ne_zero_iff.mpr hv
  have hnorm (r : ℕ) (o : T.Orbit g n r) :
      V⁻¹*(∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
            ((T.cut o).boundaryLengths x.val c)))*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=
      ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
    rw [←lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV)]
    apply lintegral_congr
    intro x
    have hp : (∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
        ((T.cut o).boundaryLengths x.val c)))=ENNReal.ofReal ((T.cut o).volumeProduct G x.val) := by
      unfold MulticurveCutData.volumeProduct
      exact (ENNReal.ofReal_prod_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)).symm
    have he : V⁻¹*(∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
        ((T.cut o).boundaryLengths x.val c)))=
        ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n) := by
      rw [hp,ENNReal.ofReal_div_of_pos hv,div_eq_mul_inv]
      exact mul_comm _ _
    calc
      _ = (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          (V⁻¹*∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
            ((T.cut o).boundaryLengths x.val c))))*∏e,ENNReal.ofReal (x.val e) := by ac_rfl
      _ = _ := by rw [he]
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
  have hMeas : Measurable (fun X : G.Moduli g n (fun _=>0) =>
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          actualOrderedRootCount A hcA (T.cut o) W beta
            (WP.V5.Stage1.JointTopology.eulerCap Amax) X) :=
    Finset.measurable_sum _ (fun r _ => (hLaw r).1.const_mul _)
  refine ⟨hMeas,?_⟩
  have hUn : (∫⁻X,(fun X : G.Moduli g n (fun _=>0) =>
      ∑r∈Finset.range (WP.V5.Stage1.JointTopology.eulerCap Amax+3),
        (r.factorial : ℝ≥0∞)⁻¹ * ∑o : T.Orbit g n r,
          actualOrderedRootCount A hcA (T.cut o) W beta
            (WP.V5.Stage1.JointTopology.eulerCap Amax) X) X ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (M+3),(r.factorial : ℝ≥0∞)⁻¹ *
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞) *
              ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
                ((T.cut o).boundaryLengths x.val c))) *
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
    rw [lintegral_finsetSum _ (fun r _=>(hLaw r).1.const_mul _)]
    apply Finset.sum_congr rfl
    intro r _hr
    rw [lintegral_const_mul _ (hLaw r).1,(hLaw r).2]
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hmass,hUn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  calc
    _ = (r.factorial : ℝ≥0∞)⁻¹*∑o : T.Orbit g n r,
        ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          (V⁻¹*∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
            (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
              ∏c,ENNReal.ofReal (wpVolume G ((T.cut o).genus c) ((T.cut o).boundaryCount c)
                ((T.cut o).boundaryLengths x.val c)))*∏e,ENNReal.ofReal (x.val e)
                  ∂positiveLengthMeasure) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _ho
      ac_rfl
    _ = _ := by simp_rw [hnorm];rfl


end WP.V5.Stage1.CountEnvelope
