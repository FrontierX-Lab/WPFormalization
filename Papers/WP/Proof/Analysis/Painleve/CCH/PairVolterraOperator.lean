import Papers.WP.Proof.Analysis.Painleve.Borel.HalfEulerInverseLipschitz
import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelPrimitiveEquation

/-! Literal integral operators for the analytic-pair local Volterra equation.
All components use the same kernel, forcing and endpoint value. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

/-- Radial kernel averaging, with an explicit real weight. -/
def pairKernelAverage (k : ℂ → ℂ) (w : ℝ → ℝ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, (w t : ℂ) * k (((t : ℂ) - 1) * z) * A ((t : ℂ) * z)

/-- The subtracted anchor integral; the fractional component is normalized by
sqrt(s/ρ), so its real parameter weight is exactly sqrt(t). -/
def pairAnchorAverage (ρ : ℝ) (k A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ρ : ℂ) * ∫ t : ℝ in 0..1, k ((ρ : ℂ) * (t : ℂ) - z) *
    ((Real.sqrt t : ℂ) * A ((ρ : ℂ) * (t : ℂ)) + B ((ρ : ℂ) * (t : ℂ)))

/-- The differential equation for the fractional coefficient A. -/
def pairAInput (k A : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(2 - z)⁻¹ * (A z / 2 + pairKernelAverage k Real.sqrt A z)

/-- The linear part of the analytic coefficient's Euler source. -/
def pairBLinear (ρ : ℝ) (k A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 - z)⁻¹ * (-(z / 2) * B z - z * pairKernelAverage k (fun _ => 1) B z +
    pairAnchorAverage ρ k A B z)

/-- Full analytic Euler source, including the actual localized forcing. -/
def pairBInput (ρ : ℝ) (k F A B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 - z)⁻¹ * F z + pairBLinear ρ k A B z

/-- The B component is the already constructed true Euler inverse. -/
def pairNextB (ρ : ℝ) (k F A B : ℂ → ℂ) : ℂ → ℂ :=
  halfEulerInverse (pairBInput ρ k F A B)

/-- Boundary normalization is imposed by a scalar evaluation, not a new
assumption: the reconstructed pair has A(ρ)+B(ρ)=qρ. -/
def pairNextA (ρ : ℝ) (k F A B : ℂ → ℂ) (qρ : ℂ) (z : ℂ) : ℂ :=
  qρ - pairNextB ρ k F A B ρ +
    complexSegmentIntegral (pairAInput k A) 0 z -
    complexSegmentIntegral (pairAInput k A) 0 ρ

lemma pairNext_anchor (ρ : ℝ) (k F A B : ℂ → ℂ) (qρ : ℂ) :
    pairNextA ρ k F A B qρ ρ + pairNextB ρ k F A B ρ = qρ := by
  unfold pairNextA
  ring

lemma pair_inverse_denominator_bound {ρ : ℝ} (hρ : ρ ≤ 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ) : ‖(2 - z)⁻¹‖ ≤ 1 := by
  have hz' : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hn := norm_sub_norm_le (2 : ℂ) z
  norm_num only [Complex.norm_two] at hn
  have hden : 1 ≤ ‖(2 : ℂ) - z‖ := by linarith
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hden

lemma pair_radial_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ closedBall (0 : ℂ) ρ :=
  complex_real_fraction_mem (convex_closedBall _ _) (by simpa using hρ) hz ht

lemma pair_kernel_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((t : ℂ) - 1) * z ∈ closedBall (0 : ℂ) (2 * ρ) := by
  have hn : ‖((t : ℂ) - 1) * z‖ ≤ ρ := by
    have h := pair_radial_mem hρ hz (show 1 - t ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have he : ((t : ℂ) - 1) * z = -(((1 - t : ℝ) : ℂ) * z) := by push_cast; ring
    rw [he, norm_neg]
    simpa only [mem_closedBall, dist_zero_right] using h
  simpa only [mem_closedBall, dist_zero_right] using hn.trans (by linarith)

lemma pair_anchor_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ρ : ℂ) * (t : ℂ) ∈ closedBall (0 : ℂ) ρ := by
  rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hρ, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right hρ ht.2

lemma pair_anchor_kernel_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (ρ : ℂ) * (t : ℂ) - z ∈ closedBall (0 : ℂ) (2 * ρ) := by
  have ha := pair_anchor_mem hρ ht
  have hz' : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
  have ha' : ‖(ρ : ℂ) * (t : ℂ)‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using ha
  rw [mem_closedBall, dist_zero_right]
  exact (norm_sub_le _ _).trans (by linarith)

end WP.Analysis.PainleveBorel
