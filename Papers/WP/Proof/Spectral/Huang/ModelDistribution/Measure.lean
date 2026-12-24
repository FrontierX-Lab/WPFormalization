import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Multiplier
import Mathlib.Analysis.Distribution.Distribution

/-! The genuine finite weighted model measure, NOT the globally singular
eta extension near x=1. Its compact distribution will be compared with T₂. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Filter CriticalCountProof CriticalMeanProof ShiftedFourier ModelZeta FiniteCauchy
open FunnelLaplace
open scoped _root_.Topology ENNReal NNReal

def finiteModelBase (b : HuangBump) (S : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 S)).withDensity (fun s => ENNReal.ofReal (waistWeight s*modelPoint b s))

def finiteWeightedModel (b : HuangBump) (S : ℝ) : Measure ℝ :=
  (finiteModelBase b S).map (modelPoint b)

lemma finite_model_density_integrable (b : HuangBump) (S : ℝ) :
    IntegrableOn (fun s : ℝ => waistWeight s*modelPoint b s) (Ioc 0 S) :=
  (waistWeight_continuous.mul (model_point_continuous b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma finite_model_density_nonneg (b : HuangBump) (S : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioc 0 S)] (fun s : ℝ => waistWeight s*modelPoint b s) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact mul_nonneg (waistWeight_nonneg hs.1.le) (by linarith [(model_point_mem b s).1])

theorem finite_model_base_isFinite (b : HuangBump) (S : ℝ) : IsFiniteMeasure (finiteModelBase b S) := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal (finite_model_density_nonneg b S)).mp
    (finite_model_density_integrable b S).hasFiniteIntegral).ne

theorem finite_weighted_model_isFinite (b : HuangBump) (S : ℝ) : IsFiniteMeasure (finiteWeightedModel b S) := by
  let : IsFiniteMeasure (finiteModelBase b S) := finite_model_base_isFinite b S
  unfold finiteWeightedModel
  infer_instance

attribute [instance] finite_model_base_isFinite finite_weighted_model_isFinite

lemma finite_weighted_model_supported (b : HuangBump) (S : ℝ) :
    finiteWeightedModel b S ((Icc 1 (huangMultiplierA b))ᶜ)=0 := by
  rw [finiteWeightedModel, Measure.map_apply (model_point_continuous b).measurable measurableSet_Icc.compl]
  have he : (modelPoint b) ⁻¹' ((Icc 1 (huangMultiplierA b))ᶜ) = ∅ := by
    ext s
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact not_not.mpr (model_point_mem b s)
  rw [he, measure_empty]

lemma finite_weighted_model_no_endpoint (b : HuangBump) (S : ℝ) (x : ℝ)
    (hx : x=1 ∨ x=huangMultiplierA b) : finiteWeightedModel b S {x}=0 := by
  have hm : MeasurableSet ((modelPoint b) ⁻¹' {x}) := (measurableSet_singleton x).preimage
    (model_point_continuous b).measurable
  rw [finiteWeightedModel, Measure.map_apply (model_point_continuous b).measurable (measurableSet_singleton x)]
  apply (withDensity_absolutelyContinuous (volume.restrict (Ioc 0 S)) _)
  rw [Measure.restrict_apply hm]
  have he : ((modelPoint b) ⁻¹' {x}) ∩ Ioc 0 S=∅ := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioc, mem_empty_iff_false, iff_false]
    intro hs
    have hphys := model_point_physical b s hs.2.1
    rcases hx with hx | hx
    · rw [hx] at hs
      exact (ne_of_gt hphys.1) hs.1
    · rw [hx] at hs
      exact (ne_of_lt hphys.2) hs.1
  rw [he, measure_empty]

lemma integral_finite_weighted_model (b : HuangBump) (S : ℝ) (phi : ℝ → ℂ) (hphi : Continuous phi) :
    (∫ x : ℝ, phi x ∂finiteWeightedModel b S) =
      ∫ s : ℝ in Ioc 0 S, ((waistWeight s*modelPoint b s : ℝ) : ℂ)*phi (modelPoint b s) := by
  rw [finiteWeightedModel, integral_map (model_point_continuous b).measurable.aemeasurable hphi.aestronglyMeasurable]
  unfold finiteModelBase
  have hf : Measurable (fun s : ℝ => ENNReal.ofReal (waistWeight s*modelPoint b s)) :=
    ENNReal.measurable_ofReal.comp (waistWeight_continuous.fun_mul (model_point_continuous b)).measurable
  have hfin : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 S)), ENNReal.ofReal (waistWeight s*modelPoint b s) < (⊤ : ℝ≥0∞) :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hf hfin (fun s => phi (modelPoint b s))]
  apply integral_congr_ae
  filter_upwards [finite_model_density_nonneg b S] with s hs
  rw [ENNReal.toReal_ofReal hs, Complex.real_smul]

end WP.V5.Spectral.ModelDistribution
