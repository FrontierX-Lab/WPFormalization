import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualEisensteinIdentification
import Papers.WP.Proof.Spectral.Huang.Polynomial.NormalizedBump
import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryCarrier
import Papers.WP.Proof.Spectral.Joint.ActualJointRealization
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Spectral.WeilPetersson.LiteralCriticalExceptional

/-! The closed energy tail on the joint family, with the full half-time comparison. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Spectral WP.V5.Task2.CriticalMoving.Wrappers
local notation "U₀" => markedBoundaryCarrier AC₀ J₀ μ₀
local notation "Y₀" => actual_joint_spectral_regularity
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1
local notation "X₀" => actualJointSpectralGeometry
local notation "Λ₀" =>
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀) actualJointSpectralRealization

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology ENNReal NNReal

local notation "Γ₀" => closed_source_graph_certificates W₀
local notation "D₀" => markedBoundarySource J₀

theorem joint_intrinsic_variation_tail :
    ∃ E : SourceEisensteinFamily W₀ Γ₀, ∃ hE : SourceEisensteinIdentification W₀ Γ₀ E,
    (∀ {g n : ℕ} (t : ℝ), 0 < t → ∀ B : ℝ≥0,
      Measurable (fun X : (G₀).Moduli g n (fun _ => 0) =>
        actualWpVariationHeatTail W₀ Γ₀ E hE X t B)) ∧
    ∀ (gs ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ θ : ℝ, 0 ≤ θ →
    Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ) →
    ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ B : ℝ≥0,
      let μ := wpProbability G₀ (gs i) (ns i)
      let F (X : (G₀).Moduli (gs i) (ns i) (fun _ => 0)) :=
        actualWpVariationHeatTail W₀ Γ₀ E hE X
      Integrable (fun X => F X t B) μ ∧ Integrable (fun X => F X (t/2) 0) μ ∧
      (∫ X, F X t B ∂μ) ≤ Real.exp (-t*(B:ℝ)/2) * (∫ X, F X (t/2) 0 ∂μ) ∧
      Real.exp (-t*(B:ℝ)/2) * (∫ X, F X (t/2) 0 ∂μ) ≤ C * Real.exp (-t*(B:ℝ)/2) := by
  classical
  have ha (g n : ℕ) (hs : WP.Stable g n) (X : (G₀).Moduli g n (fun _ => 0)) :=
    EisensteinConstantTerm.exists_actual_eisenstein_identification
      (sourceLift W₀ g n hs X).group ((literalCuspData W₀ Γ₀).atlas g n hs X)
      (measure_ne_top _ _)
  let E : SourceEisensteinFamily W₀ Γ₀ := fun g n hs X => (ha g n hs X).choose
  have hE : SourceEisensteinIdentification W₀ Γ₀ E :=
    fun g n hs X => (ha g n hs X).choose_spec
  refine ⟨E,hE,?_,?_⟩
  · intro g n t ht B
    exact actual_wp_intrinsic_variation_tail_measurable W₀ Γ₀ E hE T₀ AC₀ t ht B
  intro gs ns hn θ hθ hRate t ht
  have bound := actual_wp_expected_intrinsic_variation_tail W₀ Γ₀ E hE T₀ μ₀ AC₀
    (D₀).slices (U₀).bordered (D₀).native gs ns hn θ hθ hRate
  obtain ⟨C,hC,hhalf⟩ := bound (t/2) (half_pos ht)
  obtain ⟨_,_,hfull⟩ := bound t ht
  refine ⟨C,hC,?_⟩
  filter_upwards [hhalf,hfull] with i hi hj
  intro B
  have hhalf0 := hi 0
  have hc := hhalf0.2
  simp only [NNReal.coe_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hc
  refine ⟨(hj B).1,hhalf0.1,?_,?_⟩
  · rw [← integral_const_mul]
    refine integral_mono (hj B).1 (hhalf0.1.const_mul _) ?_
    intro X
    have hz : Ici (0 : ℝ≥0) = univ :=
      Set.eq_univ_of_forall fun x => show (0 : ℝ≥0) ≤ x from x.2
    simpa only [actualWpVariationHeatTail, hz, setIntegral_univ] using
      (actual_wp_intrinsic_variation_tail_pointwise W₀ Γ₀ E hE X t ht B).2
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

end WP.V5.Stage1.RegularizedHeat
