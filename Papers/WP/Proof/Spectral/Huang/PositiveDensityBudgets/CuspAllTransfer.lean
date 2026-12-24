import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.AllTransferUniform
import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.CuspTransferOperator
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Literal

/-! Cusp-dominated transfer for every approximation and positive support radius. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.AmbientPositive
open WP.V5.Spectral.PositiveDensityLimit WP.V5.Spectral.PositiveDensityRadon
open WP.V5.Spectral.PositiveTransferError WP.V5.Spectral.PositiveBudgets
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.PositiveDensityTransfer
open WP.V5.Spectral.PhysicalEnergy WP.V5.Spectral.PhysicalFamily
open scoped CompactlySupported

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1

local notation "S₀" => actualJointSpectralGeometry
local notation "R₀" => actualJointSpectralRealization
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "M₀" => markedBoundaryFamily J₀
local notation "D₀" => markedBoundarySource J₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

open WP.V5.Stage1.PositiveFunctional
open WP.V5.Stage1.OrbitalEndpoint WP.V5.AmbientFiniteQ

set_option maxHeartbeats 3200000 in
-- Resolve the physical Laplacian and the critical orbital integral on the same WP family.
/-- Equation V.9 for all genera and any positive support radius. The joint filter
is n tending to infinity with g/n tending to zero. -/
theorem actual_cusp_transfer_arbitrary
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (ψ : MultiplierTest) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ p : Polynomial ℝ, ∀ δ : ℝ,
      0 ≤ δ → (Polynomial.X * p).natDegree ≤ Q →
      (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - testQuotient ψ x| ≤ δ) →
      limsup (fun gn : ℕ × ℕ => if hs : Stable gn.1 gn.2 then
        ∫ X : (G₀).Moduli gn.1 gn.2 (fun _ => 0),
          |(∫ E, cuspMultiplierEnergyTest b ψ E
              ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ gn.1 gn.2 hs X).group
                (γ₀ gn.1 gn.2 hs X)) / (gn.2 : ℝ) -
            criticalOrbitalFunctional M₀
              (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L)|
            ∂wpProbability G₀ gn.1 gn.2 else 0) cuspDominatedWPFilter ≤
        C * ((1 + (Q : ℝ) ^ 2) * δ + Real.exp (-(Q : ℝ))) := by
  obtain ⟨R,C,c,hR,hC,hc,h⟩ :=
    actual_closed_operator_cusp_spectral_transfer_limsup A₀ B₀ W₀ M₀ D₀ T₀ μ₀ AC₀ S₀ R₀ γ₀ b ψ
  obtain ⟨d,hd,hLd,hcd⟩ := exists_transfer_degree c L hc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨C * (d : ℝ) ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hd'), ?_⟩
  intro Q hQ p δ hδ hdeg happ
  have hQd : Q ≤ d * Q := Nat.le_mul_of_pos_left _ hd
  have hb := h (d * Q) (hQ.trans hQd) p δ hδ (hdeg.trans hQd) happ
  obtain ⟨B,hB,ht⟩ := convolution_bounds_at_length b L hL hsupp
  have hT := polynomial_test_admissible b L B hL.le hB ht (Polynomial.X * p) Q hdeg
  have hrad : (Q : ℝ) * L ≤ ((d * Q : ℕ) : ℝ) * R := by
    rw [Nat.cast_mul]
    exact ((mul_le_mul_of_nonneg_left hLd (Nat.cast_nonneg Q)).trans_eq (mul_comm _ _)).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have he := criticalOrbitalFunctional_cutoff_independent M₀ _ _ _
    hT.2.2.2.2.2 (fun t htx => hT.2.2.2.2.2 t (hrad.trans_lt htx))
  simp only [he]
  exact hb.trans (transfer_degree_bound C c hC d hd hcd Q δ hδ)

end WP.V5.GenuineChildCut
