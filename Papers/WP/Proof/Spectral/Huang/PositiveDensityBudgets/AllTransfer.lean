import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveApplication
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Literal

/-! Transfer for arbitrary polynomial approximants with the original support radius. -/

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

private theorem genus_stable_of_sample (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)) :
    Stable g n := by
  by_contra h
  let _ := actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) h
  exact isEmptyElim (show actualWPModuli g n (fun _ => 0) from X)

/-- The normalized multiplier integral on the actual WP sample. Each point supplies
stability, so the genus sequence can have an unrestricted finite initial segment. -/
def actualPositiveValue (b : HuangBump) (ψ : MultiplierTest) (g n : ℕ)
    (X : (G₀).Moduli g n (fun _ => 0)) : ℝ :=
  (∫ e : ActualOperator.LowEnergy, ψ (energyToAboveOne b e)
    ∂ActualOperator.lowEnergyMeasure (sourceLift W₀ g n (genus_stable_of_sample g n X) X).group
      (γ₀ g n (genus_stable_of_sample g n X) X)) / (g : ℝ)

private theorem read_actual_positive (b : HuangBump) (ψ : MultiplierTest) (g n : ℕ)
    (X : (G₀).Moduli g n (fun _ => 0)) :
    actualPositiveValue b ψ g n X = exceptionalStatistic S₀ b X ψ / (g : ℝ) :=
  congrArg (fun z : ℝ => z / (g : ℝ))
    (actual_multiplier_integral A₀ B₀ W₀ S₀ R₀ γ₀ b ψ g n (genus_stable_of_sample g n X) X)

set_option maxHeartbeats 3200000 in
-- The physical spectral statistic and the actual planar functional share the canonical WP family.
/-- Equation V.7 with every positive support radius and every admissible approximation.
The two constants precede the surface sequence, the degree and the polynomial. -/
theorem actual_positive_transfer_arbitrary
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (ψ : MultiplierTest) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      ∀ lam : ℝ, lam ∈ K → Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam) →
      ∀ Q : ℕ, 1 ≤ Q → ∀ p : Polynomial ℝ, ∀ δ : ℝ, 0 ≤ δ →
      (Polynomial.X * p).natDegree ≤ Q →
      (∀ x ∈ Icc 0 (huangMultiplierA b), |p.eval x - testQuotient ψ x| ≤ δ) →
      (∀ᶠ i in atTop, Integrable (actualPositiveValue b ψ (gs i) (ns i))
        (wpProbability G₀ (gs i) (ns i))) ∧
      Filter.limsup (fun i => ∫ X : (G₀).Moduli (gs i) (ns i) (fun _ => 0),
        |actualPositiveValue b ψ (gs i) (ns i) X -
          orbitalFunctional M₀ lam (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L)|
          ∂wpProbability G₀ (gs i) (ns i)) atTop ≤
        C * ((1 + (Q : ℝ) ^ 2) * δ + Real.exp (-c * (Q : ℝ))) := by
  let R := max 1 L
  have hR : 1 ≤ R := le_max_left _ _
  have hLR : L ≤ R := le_max_right _ _
  have hsupR : tsupport (huangBumpConvolution b) ⊆ Icc (-R) R :=
    hsupp.trans (Icc_subset_Icc (neg_le_neg hLR) hLR)
  obtain ⟨B,hB,ht⟩ := convolution_bounds_at_length b R (hL.trans_le hLR) hsupR
  obtain ⟨a,U,ha,hU,hbox⟩ := compact_positive_bounds K hK hpos
  have hK' : Icc (a/2) (U+1) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    change 0 < x
    linarith [hx.1]
  obtain ⟨C,c,hC,hc,h⟩ := compact_source_transfer_error T₀ μ₀ A₀ AC₀ B₀ W₀ M₀ D₀ S₀ R₀
    b R B hR hB ht ψ (multiplier_test_exceptional ψ) (Icc (a/2) (U+1)) isCompact_Icc hK'
  refine ⟨C,c,hC,hc,?_⟩
  intro gs ns hg lam hlam hd Q hQ p δ hδ hdeg happ
  have hb := hbox lam hlam
  have hl := (tendsto_order.mp hd).1 (a/2) (by linarith [hb.1])
  have hu := (tendsto_order.mp hd).2 (U+1) (by linarith [hb.2])
  have hseq : ∀ᶠ i in atTop, (ns i : ℝ) / (gs i : ℝ) ∈ Icc (a/2) (U+1) := by
    filter_upwards [hl,hu] with i hli hui
    exact ⟨hli.le,hui.le⟩
  obtain ⟨B',hB',ht'⟩ := convolution_bounds_at_length b L hL hsupp
  have hT := polynomial_test_admissible b L B' hL.le hB' ht' (Polynomial.X * p) Q hdeg
  have hcut := orbitalFunctional_cutoff_independent M₀ lam _ ((Q : ℝ) * L) ((Q : ℝ) * R)
    hT.2.2.2.2.2 (fun t htx =>
      hT.2.2.2.2.2 t ((mul_le_mul_of_nonneg_left hLR (Nat.cast_nonneg Q)).trans_lt htx))
  have he (g n : ℕ) : actualPositiveValue b ψ g n =
      fun X => exceptionalStatistic S₀ b X ψ / (g : ℝ) :=
    funext (read_actual_positive b ψ g n)
  simp only [he, hcut]
  exact h gs ns hg lam (hpos hlam) hd hseq Q hQ p δ hδ hdeg happ

end WP.V5.GenuineChildCut
