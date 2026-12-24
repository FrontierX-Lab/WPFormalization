import Papers.WP.Proof.Coefficients.MZMarking
import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.BottomBound
import Papers.WP.Proof.Coefficients.V5CoefficientBottomTilt.BottomRates
import Papers.WP.Proof.Coefficients.V5CoefficientKernelMoments.MeanVariance
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ComplexInverse
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.RealExtension
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.DensityTaylor
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ExactCalibration
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ProfileFormula
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ProfileBounds
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.GenericMesh
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.ActualMesh
import Papers.WP.Proof.Coefficients.V5CoefficientSaddleExtension.MeshLimit
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.CoefficientDefinitions
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.OneBoundary
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Dictionary
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.CoefficientModel
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.AdjacentLimits
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GapBlock
import Papers.WP.Proof.Statements.QuantitativeAdjacent
import Papers.WP.Proof.Statements.LogarithmicComparison
import Papers.WP.Proof.Statements.TopAnchor
import Papers.WP.Proof.Statements.BracketDifferences
import Papers.WP.Proof.Statements.BottomLogBound
import Papers.WP.Proof.Statements.AdjacentEndpointLimits
import Papers.WP.Proof.Coefficients.DegreeProfileRegularity
import Papers.WP.Proof.Coefficients.InstantonNormalization
import Papers.WP.Proof.Coefficients.AdjacentBulkSecants
import Papers.WP.Proof.Coefficients.BracketAdjacentStructure
import Papers.WP.Proof.Geometry.NefMixedIntersection

/-! Coefficient-component statements for Task2.
All scalar quantities are the existing constrained numerical model, with the
existing geometric KMZ/WP bridge available separately. This file constructs no
actual moduli family or cohomological instance. -/
set_option autoImplicit false
noncomputable section
universe u v
namespace WP.Task2.CoefficientsWindows
open Set Filter Asymptotics WP.Coefficients WP.External
open scoped _root_.Topology

-- Proposed IDs: v5:def:one-boundary-coefficient-normalization, v5:eq:C3.
/-- The true boundary-volume polynomial on an explicitly supplied classical
WP geometry, together with its original factorial coefficients. -/
theorem one_boundary_polynomial (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (g : ℕ) (hg : 1 ≤ g) (L : ℝ) (hL : 0 ≤ L) :
    wpVolume G g 1 (fun _ => L) =
      ∑ k ∈ Finset.range (3*g-2+1), boundaryA P g k * L^(2*k)/(2*k+1).factorial := by
  exact WP.V5.CoefficientsVolume.one_boundary_polynomial_proof P G g hg L hL

/-- C3, including the exact mixed-class realization on the same geometry. -/
theorem coefficient_dictionary (P : PsiTheory) (R : IntersectionRealization.{u} P)
    (g k : ℕ) (hg : 1 ≤ g) (hk : k ≤ 3 * g - 2) :
    mixedJ P g k = (R.classes g 1).integral
      ((R.classes g 1).kappa₁^(3*g-2-k)*(R.classes g 1).psi 0^k) ∧
    boundaryA P g k = (oddFactorial k : ℝ)*(2*Real.pi^2)^(3*g-2-k) /
      ((3*g-2-k).factorial : ℝ) * mixedJ P g k ∧
    bracketB P g k = (4 : ℝ)^k * boundaryA P g k := by
  exact WP.V5.CoefficientsVolume.coefficient_dictionary_proof P R g k hg hk

/-- The adjacent-ratio half of C3, with exactly the valid index range. -/
theorem coefficient_adjacent_dictionary (P : PsiTheory) (g k : ℕ)
    (hg : 1 ≤ g) (hk : k < 3 * g - 2) :
    boundaryA P g k/boundaryA P g (k+1) =
      (2*Real.pi^2)/((2*(k : ℝ)+3)*(3*g-2-k : ℕ)) *
        (mixedJ P g k/mixedJ P g (k+1)) := by
  exact WP.V5.CoefficientsVolume.coefficient_adjacent_dictionary_proof P g k hg hk

-- Proposed ID: v5:eq:C5.
/-- One common C and threshold precede every admissible coefficient degree. -/
theorem coefficient_model_subexponential (P : PsiTheory) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        Real.exp (-C*(Real.log ((g : ℝ)+1))^2) ≤
          bracketB P g k/oneBoundaryBracketModel g k ∧
        bracketB P g k/oneBoundaryBracketModel g k ≤ Real.exp (C*Real.sqrt g) := by
  exact WP.V5.CoefficientsVolume.coefficient_model_subexponential_proof P

-- Proposed ID: v5:eq:C6.
theorem coefficient_model_logarithmic (P : PsiTheory) :
    ∀ ε : ℝ, 0<ε → ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      ∀ k : ℕ, k≤3*g-2 →
        |Real.log (bracketB P g k/oneBoundaryBracketModel g k)|/(g : ℝ) ≤ ε := by
  exact WP.V5.CoefficientsVolume.coefficient_model_logarithmic_proof P

-- Proposed ID: v5:eq:C9.
/-- Both sides of the fixed-marking parent-volume comparison are retained. -/
theorem coefficient_parent_volume_scale (P : PsiTheory) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g →
      c*coefficientParentScale g ≤ volumeModel P g 1 ∧
      volumeModel P g 1 ≤ C*coefficientParentScale g := by
  exact WP.V5.CoefficientsVolume.coefficient_parent_volume_scale_proof P

-- Proposed ID: v5:eq:C11.
theorem exact_degree_codimension (g k : ℕ) (hg : 1 ≤ g) (hk : k ≤ 3 * g - 2) :
    ((3*g-2-k : ℕ) : ℝ)/(2*(g : ℝ)-1) =
      (3-(2*(k : ℝ)+1)/(2*(g : ℝ)-1))/2 := by
  exact WP.V5.CoefficientsVolume.exact_degree_codimension_proof g k hg hk

-- Proposed ID: v5:eq:C13.
theorem linear_mesh_values_and_concavity (P : PsiTheory) (g : ℕ) (hg : 1 ≤ g) :
    (∀ k : ℕ, k≤3*g-2 →
      linearMeshProfile P g ((k : ℝ)/g) = logComparisonG P g k/g) ∧
    ConcaveOn ℝ (Icc (0 : ℝ) (((3*g-2 : ℕ) : ℝ)/(g : ℝ))) (linearMeshProfile P g) := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.linear_mesh_values_and_concavity_proof P g hg

-- Proposed ID: v5:eq:C14.
theorem linear_mesh_profile_limit (P : PsiTheory) (α : ℝ) (hα : α ∈ Ioo 0 3) :
    Tendsto (fun g : ℕ => linearMeshProfile P g α) atTop (𝓝 (logDegreeProfile α)) := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.linear_mesh_profile_limit_proof P α hα

-- Proposed ID: v5:eq:C15.
theorem exact_profile_derivative (α : ℝ) (hα : α ∈ Ioo 0 3) :
    HasDerivAt logDegreeProfile
      (Real.log (saddleZeta ((3-α)/2)/(2*α*(3-α)))) α := by
  exact WP.V5.CoefficientsVolume.exact_profile_derivative_proof α hα

-- Proposed IDs: v5:eq:C16 and v5:eq:C17.
theorem interior_mixed_ratio_limit (P : PsiTheory) (ks : ℕ → ℕ) (α : ℝ)
    (hα : α ∈ Ioo 0 3) (hk : ∀ᶠ g in atTop, ks g < 3 * g - 2)
    (hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)) :
    Tendsto (fun g : ℕ => mixedJ P g (ks g) / ((g : ℝ)^2*mixedJ P g (ks g+1)))
      atTop (𝓝 (2*α*(3-α)/saddleZeta ((3-α)/2))) := by
  exact WP.V5.CoefficientsVolume.interior_mixed_ratio_limit_proof P ks α hα hk hlim

theorem interior_boundary_ratio_limit (P : PsiTheory) (ks : ℕ → ℕ) (α : ℝ)
    (hα : α ∈ Ioo 0 3) (hk : ∀ᶠ g in atTop, ks g < 3 * g - 2)
    (hlim : Tendsto (fun g : ℕ => (ks g : ℝ)/g) atTop (𝓝 α)) :
    Tendsto (fun g : ℕ => boundaryA P g (ks g)/boundaryA P g (ks g+1))
      atTop (𝓝 (2*Real.pi^2/saddleZeta ((3-α)/2))) := by
  exact WP.V5.CoefficientsVolume.interior_boundary_ratio_limit_proof P ks α hα hk hlim

-- Proposed ID: v5:eq:C19.
theorem degree_saddle_top_taylor :
    (fun t : ℝ => trigDensity t-(3-t^2/5)) =O[𝓝[≠] (0 : ℝ)] (fun t => t^4) := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.degree_saddle_top_taylor_proof

-- Proposed ID: v5:eq:C20.
theorem top_positive_codimension_limits (P : PsiTheory) (ms : ℕ → ℕ)
    (hm : ∀ᶠ g in atTop, 1 ≤ ms g ∧ ms g ≤ 3 * g - 2)
    (hlim : Tendsto (fun g : ℕ => (ms g : ℝ)/g) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => mixedJ P g (3*g-2-ms g) /
      ((g : ℝ)^2*mixedJ P g (3*g-2-ms g+1))) atTop (𝓝 (12/5)) ∧
    Tendsto (fun g : ℕ =>
      (boundaryA P g (3*g-2-ms g)/boundaryA P g (3*g-2-ms g+1)) /
        (4*Real.pi^2*(g : ℝ)/(5*ms g))) atTop (𝓝 1) := by
  exact WP.V5.CoefficientsVolume.top_positive_codimension_limits_proof P ms hm hlim

-- Proposed ID: v5:eq:C22.
/-- The actual H(0) tilted coefficient mass is used; displacement is k+1/2. -/
theorem bottom_tilted_mass_lower :
    ∃ c₀ c C : ℝ, 0<c₀ ∧ c₀<1 ∧ 0<c ∧ 0<C ∧
      ∃ G : ℕ, ∀ g : ℕ, G≤g → 1≤g → ∀ k : ℕ,
        (k : ℝ)≤c₀*g → k≤3*g-2 →
        c/Real.sqrt g * Real.exp (-C*((k : ℝ)+1)^2/g) ≤
          tiltedKernelMass (r 0) (complexity g 1) (3*g-2-k) := by
  exact WP.V5.CoefficientsVolume.BottomTilt.bottom_tilted_mass_lower_proof

-- Proposed ID: v5:eq:C24.
theorem bottom_ratio_gap_block (P : PsiTheory) (g k : ℕ) (hg : 1 ≤ g)
    (hk : k < 3 * g - 2) (η : ℝ) (hη : 0 < η)
    (hgap : 1 + η ≤ bracketAdjacentRatio P g k) :
    let δ : ℝ := η/(2*(2+η))
    ∀ j : ℕ, k≤j → j<3*g-2 → (j : ℝ)≤(1+δ)*k →
      oneBoundaryRatioWeight g j/oneBoundaryRatioWeight g k ≤ 1+δ ∧
      1+η/2≤bracketAdjacentRatio P g j := by
  exact WP.V5.CoefficientsVolume.bottom_ratio_gap_block_proof P g k hg hk η hη hgap

-- Proposed IDs: v5:eq:C25 and v5:eq:QC8, with one common small cutoff.
theorem small_and_intermediate_bottom_rates (P : PsiTheory) :
    ∃ δ₀ C : ℝ, 0<δ₀ ∧ δ₀<1 ∧ 0<C ∧ ∃ G : ℕ,
      ∀ g : ℕ, G≤g → 1≤g →
        (∀ k : ℕ, k<3*g-2 → (k : ℝ)≤δ₀*Real.sqrt g →
          0≤bracketAdjacentRatio P g k-1 ∧
          bracketAdjacentRatio P g k-1≤C*((k : ℝ)+1)/g) ∧
        (∀ k : ℕ, k<3*g-2 → δ₀*Real.sqrt g≤k →
          (k : ℝ)≤(g : ℝ)^(3/4 : ℝ) →
          0≤bracketAdjacentRatio P g k-1 ∧
          bracketAdjacentRatio P g k-1≤C*(Real.log ((g : ℝ)+1)/Real.sqrt k+
            Real.sqrt ((k : ℝ)/g)+1/(k : ℝ))) := by
  exact WP.V5.CoefficientsVolume.BottomTilt.small_and_intermediate_bottom_rates_proof P

-- Proposed ID: v5:def:regularized-degree-saddle.
/-- Analytic extensions near both endpoints are asserted existentially.
The clamped infimum function itself is not falsely declared globally analytic. -/
theorem regularized_saddle_analytic_extensions :
    ∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) (3/2)⊆U ∧
      ∃ ζ χ : ℝ → ℝ, AnalyticOnNhd ℝ ζ U ∧ AnalyticOnNhd ℝ χ U ∧
        (∀ u∈U, 0<χ u) ∧ ζ 0=0 ∧ χ 0=1/5 ∧
        (∀ u∈Icc (0 : ℝ) (3/2), ζ u=saddleZeta u ∧ χ u=saddleChi u) ∧
        ∀ u∈Ioc (0 : ℝ) (3/2), χ u=u/ζ u := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.regularized_saddle_analytic_extensions_proof

-- Proposed ID: v5:eq:QC3.
/-- Derivatives at alpha=3 are taken within the physical degree interval. -/
theorem degree_profile_regularized_bounds :
    adjacentProfileQ 3=12/5 ∧ logDegreeProfile 3=0 ∧
    ∃ C : ℝ, 0<C ∧ ∀ α∈Ioc (0 : ℝ) 3,
      HasDerivWithinAt logDegreeProfile (-Real.log (adjacentProfileQ α))
        (Icc (0 : ℝ) 3) α ∧
      |derivWithin (fun u => -Real.log (adjacentProfileQ u)) (Icc (0 : ℝ) 3) α| ≤
        C*(1+1/α) := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.degree_profile_regularized_bounds_proof

-- Proposed ID: v5:eq:C10.
/-- The law is the actual Taylor-coefficient law of H(z)/H(zw), with its
normalization, first and centered second moments stated explicitly. -/
theorem unscaled_tilted_mean_variance (z : ℝ) (hz : z ∈ Ioc (0 : ℝ) (r 0)) :
    (∀ j : ℕ, 0≤tiltedKernelMass z 1 j) ∧ HasSum (tiltedKernelMass z 1) 1 ∧
    HasSum (fun j : ℕ => (j : ℝ)*tiltedKernelMass z 1 j) (unscaledMean z) ∧
    HasSum (fun j : ℕ => ((j : ℝ)-unscaledMean z)^2*tiltedKernelMass z 1 j)
      (z*deriv unscaledMean z) ∧
    unscaledMean z=(3-trigDensity (Real.sqrt (2*z)))/2 ∧
    0<z*deriv unscaledMean z := by
  exact WP.V5.CoefficientsVolume.KernelMoments.unscaled_tilted_mean_variance_proof z hz

-- Proposed ID: v5:eq:QC7.
/-- The codimension m is not replaced by its leading density approximation. -/
theorem exact_codimension_prediction_calibration :
    ∃ C : ℝ, 0<C ∧ ∀ g k : ℕ, 1≤g → 1≤k → k<3*g-2 →
      (2*(k : ℝ)+3)*(3*g-2-k : ℕ)/((trigSaddle g k)^2/2)=
        (2*(k : ℝ)+3)*(complexity g 1 : ℝ)*
          saddleChi (((3*g-2-k : ℕ) : ℝ)/(complexity g 1 : ℝ)) ∧
      |adjacentSaddlePrediction g k/((g : ℝ)^2*adjacentProfileQ ((k : ℝ)/g))-1| ≤
        C*(1/(k : ℝ)+1/(g : ℝ)) := by
  exact WP.V5.CoefficientsVolume.SaddleExtension.exact_codimension_prediction_calibration_proof

-- Proposed ID: v5:ext:mz-bracket-difference.
/-- The literal fixed-marking unnormalized difference bound, with factor16. -/
theorem mirzakhani_zograf_one_marking_difference (P : PsiTheory) (g k : ℕ)
    (hg : 1 ≤ g) (hk : 1 ≤ k) (hN : k < 3 * g - 2) :
    0≤bracketB P g k-bracketB P g (k+1) ∧
    bracketB P g k-bracketB P g (k+1) ≤
      16*(((k : ℝ)+1)*volumeModel P g 0+(k : ℝ)*volumeModel P (g-1) 2) := by
  exact WP.Coefficients.MZ.one_marking_difference P g k hg hk hN

end WP.Task2.CoefficientsWindows
