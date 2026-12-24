import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale conversion for the unary alternating embedding, using the
original one-type offspring deviation and size-biased label variance. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The alternating height parameter from (17), when both offspring
means are one and the type-one offspring law is a Dirac mass. -/
theorem actualAlternating_heightSigma_eq (σ : ℝ) (hσ : 0 ≤ σ) :
    (1 : ℝ) / 2 * Real.sqrt (σ ^ 2 + σ ^ 2) = σ / Real.sqrt 2 := by
  rw [show σ ^ 2 + σ ^ 2 = 2 * σ ^ 2 by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hσ]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [h2]
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Formula (19) leaves half the original size-biased edge variance
because the inserted unary edge has zero spatial displacement. -/
theorem actualAlternating_labelSigma_eq (v : ℝ) :
    Real.sqrt ((1 : ℝ) / 2 * (v + 0)) = Real.sqrt (v / 2) := by
  congr 1
  ring

/-- At the very same grid, the native black depth is half the embedded
depth; the resulting native height coefficient is (2/sigma). -/
theorem actualAlternating_blackHeightCoefficient (σ : ℝ) (hσ : 0 < σ) :
    (2 * Real.sqrt 2 / (σ / Real.sqrt 2)) / 2 = 2 / σ := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hσ.ne',h2]
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The unary insertion keeps the native black label. Formula (20)
therefore yields the black coefficient from the size-biased variance. -/
theorem actualAlternating_blackLabelCoefficient (σ v : ℝ) (hσ : 0 < σ) (hv : 0 ≤ v) :
    Real.sqrt 2 * Real.sqrt (v / 2) * Real.sqrt (Real.sqrt 2) /
        Real.sqrt (σ / Real.sqrt 2) =
      Real.sqrt (2 * v / σ) := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hP : 0 < σ / Real.sqrt 2 := div_pos hσ h2
  have hLeft : 0 ≤ Real.sqrt 2 * Real.sqrt (v / 2) * Real.sqrt (Real.sqrt 2) /
      Real.sqrt (σ / Real.sqrt 2) := by positivity
  apply (sq_eq_sq₀ hLeft (Real.sqrt_nonneg _)).mp
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt h2.le,Real.sq_sqrt (by positivity : 0 ≤ v / 2),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),Real.sq_sqrt hP.le,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * v / σ)]
  field_simp [h2.ne',hσ.ne']
  linear_combination v * (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num))

/-- After physical-leaf normalization, the label variance-to-height
ratio is the variance per physical spine edge. -/
theorem actualPhysicalLabelCoefficient_of_renewalVariance (σ v m α vStep : ℝ)
    (hσ : 0 < σ) (hm : 0 ≤ m) (hα : 0 < α) (hStep : 0 ≤ vStep)
    (hV : v = m * vStep) :
    Real.sqrt (2 * v / σ) / Real.sqrt (Real.sqrt α) =
      Real.sqrt ((2 * m / σ / Real.sqrt α) * vStep) := by
  subst v
  have hA : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hS : 0 < Real.sqrt (Real.sqrt α) := Real.sqrt_pos.2 hA
  have hLeft : 0 ≤ Real.sqrt (2 * (m * vStep) / σ) / Real.sqrt (Real.sqrt α) := by
    exact div_nonneg (Real.sqrt_nonneg _) hS.le
  apply (sq_eq_sq₀ hLeft (Real.sqrt_nonneg _)).mp
  rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ 2 * (m * vStep) / σ),
    Real.sq_sqrt hA.le,Real.sq_sqrt (by positivity : 0 ≤ 2 * m / σ / Real.sqrt α * vStep)]
  ring

/-- The published physical height scale and the published physical
one-step variance produce the published snake label scale. -/
theorem actualPhysicalLabelCoefficient_published (c J γ : ℝ)
    (hc : 0 < c) (hJ : 0 < J) (hγ : 0 < γ) :
    Real.sqrt ((2 * γ / J) * (8 * Real.pi ^ 2 * J / (3 * c * γ))) =
      4 * Real.pi / Real.sqrt (3 * c) := by
  have hR : 0 < Real.sqrt (3 * c) := Real.sqrt_pos.2 (by positivity)
  have hLeft : 0 ≤ (2 * γ / J) * (8 * Real.pi ^ 2 * J / (3 * c * γ)) := by positivity
  have hRight : 0 ≤ 4 * Real.pi / Real.sqrt (3 * c) := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hRight).mp
  rw [Real.sq_sqrt hLeft,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 3 * c)]
  field_simp [hJ.ne',hγ.ne',hc.ne']
  ring

end WP.V5.Brownian.BC.OrdinaryOffspring
