import
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCountMatching
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPBoundedMovingCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeModelMean
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPaperPremises
import
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedPhysicalEstimates
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.PhysicalGrowingCampbell
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedTrial
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMomentTransfer
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedLogMoment
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMomentLimit
import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTailMoment
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMeasurable
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Moving counts and moment lower bounds for one physical WP catalogue. -/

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
  WP.V5.AmbientSpectral.AmbientSpectralRealization.toLegacy (A := U₀)
    actualJointSpectralRealization

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Stage1.ActualPointProcessMatching
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Critical.DisjointPants WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

local notation "Γ₀" => closed_source_graph_certificates W₀
local notation "D₀" => markedBoundarySource J₀
local notation "cat₀" => originalMomentCatalogue AC₀ K₀ W₀

variable (n : ℕ → ℕ)
  (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
  (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)

include hc hclog in
theorem joint_catalogue_count (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    Tendsto (fun g => wpProbability (G₀) g (n g) {X |
      (pantsEnergyCount (H₀) X (1 / 4 - (a + η) * (cuspScale g (n g)) ^ 2) : ℝ≥0∞) ≤
        sourcePositiveCount W₀ Γ₀ Y₀ g (n g) (1 / 4 - a * (cuspScale g (n g)) ^ 2) X})
      atTop (𝓝 1) :=
  wp_moving_count_probability_of_original_catalogue AC₀ K₀ W₀ R₀ μ₀ n hc hclog
    (D₀).slices (U₀).bordered (D₀).native FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega) Γ₀ Y₀ a η ha hη

include hc hclog in
theorem joint_catalogue_rate :
    ∃ loss : ℕ → ℝ,
      (∀ᶠ g : ℕ in atTop, 0 ≤ loss g ∧ OriginalK27FirstMomentBounds AC₀ K₀ W₀ n g (loss g)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, loss g ≤ (g : ℝ) ^ (-1 / 2 + ε) :=
  wp_moving_original_k27_shared_first_moment_rate AC₀ K₀ W₀ R₀ μ₀ n hc hclog

include hc hclog in
theorem joint_catalogue_transfer :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g in atTop, ∀ X : (G₀).Moduli g (n g) (fun _ => 0),
      retainedPantsPhysicalDeficit H₀ (cat₀ n g X) ≤
        (1/4 - sourceActualGap W₀ Γ₀ g (n g) X) + ε * (cuspScale g (n g))^2 :=
  wp_moving_actual_gap_ge_retained_of_original_trials T₀ AC₀ K₀ (D₀).slices
    (U₀).bordered (D₀).native FunnelLongWaist.literalFunnelFamily
    (by unfold WP.Stable; omega) Γ₀ Y₀ n hc hclog (cat₀ n)
    (original_moment_catalogue_geometry AC₀ K₀ W₀ n hc hclog)

include hc hclog in
theorem joint_catalogue_moment_lower (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ (L : ℕ → ℝ) (A Cpair : ℝ), 0 < A ∧ 0 < Cpair ∧
      (∀ᶠ g : ℕ in atTop, 0 ≤ L g ∧ L g ≤ A / (g : ℝ) ^ ρ) ∧
      OriginalRetainedClosedThresholdMoments n (cat₀ n) L Cpair ∧
      (∀ᶠ g : ℕ in atTop, ∀ p : ℝ, 0 < p →
        let c := cuspScale g (n g)
        let α := (n g:ℝ)*(n g-1)/g
        (1-L g)*α*edgeIntensityConstant *
          (∫ t in Ioo (c^2) (1/4:ℝ), p*t^(p-1)*edgeProfileTailLength t) -
          ((p*Cpair)/2)*c^4*(∫ t in Ioo (c^2) (1/4:ℝ), t^(p-3)) ≤
          ∫ X, (retainedPantsPhysicalDeficit H₀ (cat₀ n g X))^p ∂wpProbability (G₀) g (n g)) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ g in atTop,
        (∫ X, (retainedPantsPhysicalDeficit H₀ (cat₀ n g X))^p ∂wpProbability (G₀) g (n g)) /
          (cuspScale g (n g))^2 ≤
        (∫ X, (1/4 - sourceActualGap W₀ Γ₀ g (n g) X)^p ∂wpProbability (G₀) g (n g)) /
          (cuspScale g (n g))^2 + ε) := by
  obtain ⟨hp, _⟩ := original_moving_log_waist_regime n hc hclog
  have hm := original_retained_window_deficit_measurable T₀ AC₀ K₀ W₀ n hc (cat₀ n)
    (original_moment_catalogue_geometry AC₀ K₀ W₀ n hc hclog)
    (original_moment_catalogue_windows AC₀ K₀ W₀ n hc hclog)
  obtain ⟨L, A, Cpair, hA, hPair, hLoss, hEst⟩ :=
    wp_moving_original_k27_closed_threshold_moments AC₀ K₀ W₀ R₀ μ₀ n hc hclog ρ hρ hρ'
  refine ⟨L, A, Cpair, hA, hPair, hLoss, hEst, ?_, ?_⟩
  · have ht : Tendsto (fun g => (cuspScale g (n g))^2) atTop (𝓝 0) := by
      simpa using hc.pow 2
    unfold OriginalRetainedClosedThresholdMoments at hEst
    filter_upwards [hp, hm, hEst, ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      eventually_ge_atTop (2:ℕ)] with g hpos hmeas hI hlt hg
    intro p h
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hn : 0 < n g := by
      by_contra! hz
      have hz' : n g = 0 := by omega
      simp only [cuspScale, hz', Nat.cast_zero, zero_div, lt_irrefl] at hpos
    exact wp_retained_pants_moment_lower_K27 H₀ hs hn (cat₀ n g) hmeas p
      ((cuspScale g (n g))^2) (cuspScale g (n g)) ((n g:ℝ)*(n g-1)/g) (L g) Cpair
      h (sq_pos_of_pos hpos) hlt
      (fun t hx => (hI t ⟨hx.1.le, hx.2⟩).1) (fun t hx => (hI t ⟨hx.1.le, hx.2⟩).2.1)
      (fun t hx => (hI t ⟨hx.1.le, hx.2⟩).2.2.1) (fun t hx => (hI t ⟨hx.1.le, hx.2⟩).2.2.2)
  · exact wp_moving_actual_moment_ge_retained Γ₀ Y₀ n hp (cat₀ n) hm
      (joint_catalogue_transfer n hc hclog)

end WP.V5.Stage1.LiteralCutTransplant
