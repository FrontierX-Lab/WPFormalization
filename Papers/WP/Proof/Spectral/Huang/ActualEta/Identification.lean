import Papers.WP.Proof.Spectral.Huang.ActualEta.PhysicalMeasure
import Papers.WP.Proof.Spectral.Huang.ActualEta.LocalUniqueness
import Papers.WP.Proof.Spectral.CriticalMatching.HuangPrefixCDF.TailBuffer
import Papers.WP.Proof.External.Classical.BJPFunnelZetaContinuation
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.LiteralContour

/-! Actual exceptional-measure identification. Every comparison is first
made on a finite tail bounded away from1, then exhausted onAboveOne. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualEta
open MeasureTheory Set Complex Filter CriticalCountProof CriticalMeanProof CriticalMeanSource
open WP.V5.Task2.CriticalMoving ModelDistribution NormalQuadraticWaist FunnelLaplace
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open NativeFullAssembly WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
  (A : HuangCarrierGeometry G H) (b : HuangBump) (V : ActualExceptionalRealization G H A b)

lemma actual_measure_tail_lt_top (q : ℝ) (hq : 1 < q) : V.measureOnReal (Ioi q) < ⊤ := by
  let : IsLocallyFiniteMeasure V.eta := V.locallyFinite
  have hf := WP.V5.Stage1.HuangPrefixCDF.aboveOne_tail_lt_top V.eta (huangMultiplierA b) V.supported q hq
  rw [ActualExceptionalRealization.measureOnReal,Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
  have hm : V.eta ((fun x : AboveOne => x.val) ⁻¹' Ioi q) ≤ V.eta {x : AboveOne | q ≤ x.val} :=
    measure_mono (fun (x : AboveOne) (hx : q < x.val) => hx.le)
  exact hm.trans_lt hf

lemma actual_measure_outside_aboveOne : V.measureOnReal ((Ioi (1 : ℝ))ᶜ)=0 := by
  rw [ActualExceptionalRealization.measureOnReal,
    Measure.map_apply measurable_subtype_coe measurableSet_Ioi.compl]
  have he : (fun x : AboveOne => x.val) ⁻¹' ((Ioi (1 : ℝ))ᶜ)=∅ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_Ioi,mem_empty_iff_false,iff_false]
    exact not_not.mpr x.property
  rw [he,measure_empty]

/-- Genuine local finite measure equality, not merely equality of selected
moments. No atom at the critical upper endpoint is dropped. -/
theorem actual_eta_restrict_above_one
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ModelZeta.ActualZetaContinuation Z) (q : ℝ) (hq : 1 < q) :
    V.measureOnReal.restrict (Ioi q)=(physicalModelMultiplierMeasure b).restrict (Ioi q) := by
  let : IsFiniteMeasure (V.measureOnReal.restrict (Ioi q)) :=
    isFiniteMeasure_restrict.mpr (actual_measure_tail_lt_top G H A b V q hq).ne
  let : IsFiniteMeasure ((physicalModelMultiplierMeasure b).restrict (Ioi q)) :=
    isFiniteMeasure_restrict.mpr (physical_model_tail_lt_top b q hq).ne
  apply finite_measure_eq_of_smooth_tests_on (Ioi q) isOpen_Ioi
    (V.measureOnReal.restrict (Ioi q)) ((physicalModelMultiplierMeasure b).restrict (Ioi q))
  · rw [Measure.restrict_apply measurableSet_Ioi.compl,compl_inter_self,measure_empty]
  · rw [Measure.restrict_apply measurableSet_Ioi.compl,compl_inter_self,measure_empty]
  · intro phi hphi hc hs
    let test : RealTest := ⟨phi,hphi,hc,subset_univ _⟩
    obtain ⟨S,_hS,htail,hTest⟩ := actual_unweighted_test_finite_model
      G H A Bsrc W Dsrc F BG J PC Z hZ b V q hq
    have he := (hTest test hs).trans (physical_model_integral_finite_cutoff b phi hphi.continuous q S hs htail).symm
    have hi (mu : Measure ℝ) : (∫ x in Ioi q, phi x ∂mu)=(∫ x,phi x ∂mu) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun hxS => hx (hs hxS)))
    rw [hi,hi]
    exact he

/-- Exhaustion identifies the full exceptional measure for the supplied
actual continuation. In particular, the registered Schulze continuation
can remain the same one used in the finite contour argument. -/
theorem source_actual_exceptional_model_identification_with_continuation
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ModelZeta.ActualZetaContinuation Z) :
    actualExceptionalModelIdentificationTarget G H A Bsrc W Dsrc b V := by
  have hlocal : ∀ q : ℝ, 1 < q → V.measureOnReal.restrict (Ioi q)=
      (physicalModelMultiplierMeasure b).restrict (Ioi q) :=
    actual_eta_restrict_above_one G H A b V Bsrc W Dsrc F BG J PC Z hZ
  have hu : (⋃ n : ℕ, Ioi (1+1/((n : ℝ)+1)))=Ioi (1 : ℝ) := by
    ext x
    simp only [mem_iUnion,mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      have hpos : 0 < 1/((n : ℝ)+1) := by positivity
      linarith
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < x-1 by linarith)
      exact ⟨n,by linarith⟩
  have heq : V.measureOnReal.restrict (Ioi (1 : ℝ))=
      (physicalModelMultiplierMeasure b).restrict (Ioi (1 : ℝ)) := by
    rw [← hu,Measure.restrict_iUnion_congr]
    intro n
    apply hlocal
    have hpos : 0 < 1/((n : ℝ)+1) := by positivity
    linarith
  have haV : ∀ᵐ x ∂V.measureOnReal, x ∈ Ioi (1 : ℝ) :=
    ae_iff.mpr (actual_measure_outside_aboveOne G H A b V)
  have haM : ∀ᵐ x ∂physicalModelMultiplierMeasure b, x ∈ Ioi (1 : ℝ) :=
    ae_iff.mpr (physical_model_outside_aboveOne b)
  change V.measureOnReal=physicalModelMultiplierMeasure b
  rwa [Measure.restrict_eq_self_of_ae_mem haV,Measure.restrict_eq_self_of_ae_mem haM] at heq

set_option linter.unusedVariables false in
/-- Compatibility entry point for the full source identity. Its proof
uses the literal funnel and normalized Schulze continuation, as does the
exceptional-measure comparison on the finite Cauchy contour. -/
theorem source_actual_exceptional_model_identification
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    actualExceptionalModelIdentificationTarget G H A Bsrc W Dsrc b V := by
  exact source_actual_exceptional_model_identification_with_continuation
    G H A b V Bsrc W Dsrc SchulzeExact.literalNormalSourceFamily
    literal_core_geodesic_background WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
    (ZetaSplit.literalSchulzeZeta SchulzePrior.joint_normalized_continuity)
      (ZetaSplit.literal_schulze_zeta_continuation SchulzePrior.joint_normalized_continuity)

/-- The critical upper endpoint has no exceptional atom. It was INCLUDED
in the preceding compact-distribution comparison; it is not removed by an
open-interval convention. -/
theorem source_actual_exceptional_model_and_no_upper_atom
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    actualExceptionalModelIdentificationTarget G H A Bsrc W Dsrc b V ∧
      V.measureOnReal {huangMultiplierA b}=0 := by
  have he := source_actual_exceptional_model_identification G H A b V Bsrc W Dsrc F BG J PC
  refine ⟨he,?_⟩
  change V.measureOnReal=physicalModelMultiplierMeasure b at he
  rw [he,physical_model_no_upper_atom]

end WP.V5.Spectral.ActualEta
