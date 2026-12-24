import Papers.WP.Proof.Spectral.Huang.JointCompletion.ActualJointHeatBounds
import Papers.WP.Proof.Spectral.Huang.JointCompletion.ActualJointRooted
import Papers.WP.Proof.Spectral.Huang.JointCompletion.InverseLayers

/-! The inverse-length identity with the original simple WP count under the integral. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory Filter
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.ShortCount WP.V5.Spectral.AllGenusShort
open WP.V5.Spectral.SimpleOneEdge WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat WP.V5.Stage1.RegularizedHeat.HeatExpectation
open scoped ENNReal

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
set_option maxHeartbeats 3000000 in
-- Resolve the common moduli spaces under both the expected count and inverse-length law.
theorem actual_joint_inverse_layers (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g n : ℕ, N ≤ n → (g : ℝ) ≤ α * (n : ℝ) →
        ∀ d ∈ Ioc (0 : ℝ) 1,
          (∫ X, simpleInverseSum (H := H₀) X d ∂wpProbability G₀ g n) =
            (d⁻¹ * (∫ X, simpleCurveCount H₀ X d ∂wpProbability G₀ g n) +
              ∫ s in Icc (0 : ℝ) d, (s ^ 2)⁻¹ *
                (∫ X, simpleCurveCount H₀ X s ∂wpProbability G₀ g n)) ∧
          (∫ X, simpleInverseSum (H := H₀) X d ∂wpProbability G₀ g n) ≤ C * (n : ℝ) * d := by
  obtain ⟨C, hC, N, hN, h⟩ := actual_joint_short_simple_intensity α hα
  refine ⟨C, hC, N, hN, ?_⟩
  intro g n hn hg d hd
  have hn3 := hN.trans hn
  have hs := (h g n hn hg).2.2
  have hu := hs d hd.1.le hd.2
  refine ⟨?_, hu.2.2.2.2⟩
  let R (x : ℝ) := ENNReal.ofReal (x * originalSingleCutDensity T₀ g n x)
  have hm : Measurable R :=
    (measurable_id.mul (originalSingleCutDensity_measurable T₀ g n)).ennreal_ofReal
  have hz (X : (G₀).Moduli g n (fun _ => 0)) : 0 ≤ simpleInverseSum (H := H₀) X d := by
    exact Finset.sum_nonneg fun γ _ => div_nonneg zero_le_one ((H₀).length_pos γ).le
  have hc (s : ℝ) (X : (G₀).Moduli g n (fun _ => 0)) : 0 ≤ simpleCurveCount H₀ X s :=
    Nat.cast_nonneg _
  refine inverse_length_expectation hd.1.le R hm
    (fun s => ∫ X, simpleCurveCount H₀ X s ∂wpProbability G₀ g n)
    _ (integral_nonneg hz) (fun s _ => integral_nonneg (hc s)) ?_ ?_
  · intro s hs'
    have hL := (actual_joint_simple_density g n hn3 s (fun _ => 1) measurable_const).2
    have hEq (X : (G₀).Moduli g n (fun _ => 0)) :
        originalSimpleLengthSum (H := H₀) X s (fun _ => 1) =
          ENNReal.ofReal (simpleCurveCount H₀ X s) := by
      simp [originalSimpleLengthSum, simpleCurveCount, simpleLengthFamily]
    simp_rw [hEq, one_mul] at hL
    exact (ofReal_integral_eq_lintegral_ofReal (hs s hs'.1 (hs'.2.trans hd.2)).1
      (ae_of_all _ (hc s))).trans hL
  · have hL := (actual_joint_simple_density g n hn3 d
      (fun x => ENNReal.ofReal (1 / x)) (by fun_prop)).2
    have hEq (X : (G₀).Moduli g n (fun _ => 0)) :
        originalSimpleLengthSum (H := H₀) X d (fun x => ENNReal.ofReal (1 / x)) =
          ENNReal.ofReal (simpleInverseSum (H := H₀) X d) := by
      unfold simpleInverseSum
      rw [ENNReal.ofReal_sum_of_nonneg (fun γ _ =>
        div_nonneg zero_le_one ((H₀).length_pos γ).le)]
      rfl
    simp_rw [hEq] at hL
    exact (ofReal_integral_eq_lintegral_ofReal hu.2.1 (ae_of_all _ hz)).trans hL

end WP.V5.GenuineChildCut
