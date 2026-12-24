import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.AllTransfer

/-! The positive-density transfer estimate with a common exponential rate. -/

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

/-- Enlarging the degree allowance preserves a fixed polynomial and can absorb
the original decay rate into a new front constant. -/
theorem exists_transfer_degree (c L : ℝ) (hc : 0 < c) :
    ∃ d : ℕ, 1 ≤ d ∧ L ≤ (d : ℝ) ∧ 1 ≤ c * d := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max (max 1 L) (1 / c))
  have h1 := (le_max_left 1 L).trans ((le_max_left _ _).trans hd.le)
  refine ⟨d, by exact_mod_cast h1, (le_max_right 1 L).trans ((le_max_left _ _).trans hd.le), ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hd.le)

/-- The rate in this estimate is independent of the compact density set. -/
theorem transfer_degree_bound (C c : ℝ) (hC : 1 ≤ C) (d : ℕ)
    (hd : 1 ≤ d) (hc : 1 ≤ c * d) (Q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    C * ((1 + ((d * Q : ℕ) : ℝ) ^ 2) * δ + Real.exp (-c * ((d * Q : ℕ) : ℝ))) ≤
      C * (d : ℝ) ^ 2 * ((1 + (Q : ℝ) ^ 2) * δ + Real.exp (-(Q : ℝ))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd'
  have hex : Real.exp (-c * ((d : ℝ) * Q)) ≤ Real.exp (-(Q : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) Q)]
  have he := hex.trans (le_mul_of_one_le_left (Real.exp_pos _).le hd2)
  rw [Nat.cast_mul, mul_assoc C, mul_add ((d : ℝ) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  refine add_le_add ?_ he
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  linarith only [hd2]

set_option maxHeartbeats 2600000 in
-- The orbital functional and degree enlargement use the same dependent marked boundary model.
/-- Equation V.7 with exponent one for all compact density sets. Only the degree
allowance changes in the proof. The result uses the original polynomial and cutoff. -/
theorem actual_positive_transfer_uniform
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (ψ : MultiplierTest) (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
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
        C * ((1 + (Q : ℝ) ^ 2) * δ + Real.exp (-(Q : ℝ))) := by
  obtain ⟨C,c,hC,hc,h⟩ := actual_positive_transfer_arbitrary b L hL hsupp ψ K hK hpos
  obtain ⟨d,hd,_,hcd⟩ := exists_transfer_degree c L hc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨C * (d : ℝ) ^ 2, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hd'), ?_⟩
  intro gs ns hg lam hlam hlim Q hQ p δ hδ hdeg happ
  have hQd : Q ≤ d * Q := Nat.le_mul_of_pos_left _ hd
  obtain ⟨hi,hb⟩ := h gs ns hg lam hlam hlim (d * Q) (hQ.trans hQd)
    p δ hδ (hdeg.trans hQd) happ
  obtain ⟨B,hB,ht⟩ := convolution_bounds_at_length b L hL hsupp
  have hT := polynomial_test_admissible b L B hL.le hB ht (Polynomial.X * p) Q hdeg
  have hU := polynomial_test_admissible b L B hL.le hB ht (Polynomial.X * p)
    (d * Q) (hdeg.trans hQd)
  have he := orbitalFunctional_cutoff_independent M₀ lam _ _ _ hT.2.2.2.2.2 hU.2.2.2.2.2
  refine ⟨hi, ?_⟩
  simp only [he]
  exact hb.trans (transfer_degree_bound C c hC d hd hcd Q δ hδ)

end WP.V5.GenuineChildCut
