import Papers.WP.Proof.Analysis.Painleve.GIKMAlgebraicRotation
import Papers.WP.Proof.Analysis.PolarContour

/-! One actual pole-free radius for the closed fundamental GIKM wedge.
The radius is independent of the coefficient index. -/
noncomputable section
namespace WP.Analysis.PainleveContourActual
open Set Filter Complex PainleveGIKMActual
open WP.External.PainleveAnalytic
open scoped Topology

def contourAngle : ℝ := -2 * Real.pi / 5

lemma ray_square (θ r : ℝ) : (ray θ r) ^ 2 = ray (2 * θ) (r ^ 2) := by
  unfold ray
  rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  congr 2
  push_cast
  ring

lemma exp_eq_ray (w : ℂ) : Complex.exp w = ray w.im (Real.exp w.re) := by
  have he : w = (w.re : ℂ) + I * (w.im : ℂ) := by apply Complex.ext <;> simp
  calc
    Complex.exp w = Complex.exp ((w.re : ℂ) + I * (w.im : ℂ)) := congrArg Complex.exp he
    _ = _ := by rw [Complex.exp_add, ← Complex.ofReal_exp]; rfl

/-- This common radius excludes poles on both closed radial sides and the
entire closed fundamental wedge, before any g is chosen. -/
theorem exists_contour_analytic_radius :
    ∃ R : ℝ, 1 < R ∧
      (∀ t θ : ℝ, R ≤ t → θ ∈ Icc contourAngle 0 →
        AnalyticAt ℂ (family 0) ((ray θ t) ^ 2)) ∧
      (∀ t : ℝ, R ≤ t → AnalyticAt ℂ (family 1) ((t ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨R, _hR, hA⟩ := family_sector_analytic 0 (Real.pi / 5)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨S, _hS, hB⟩ := family_sector_analytic 1 (Real.pi / 5)
    (by positivity) (by linarith [Real.pi_pos])
  refine ⟨max (max R S) 1 + 1, by linarith [le_max_right (max R S) 1], ?_, ?_⟩
  · intro t θ ht hθ
    have ht1 : 1 < t := by linarith [le_max_right (max R S) 1]
    have htR : R < t := by linarith [(le_max_left R S).trans (le_max_left (max R S) 1)]
    rw [ray_square]
    apply hA
    refine ⟨t ^ 2, 2 * θ, by nlinarith, ?_, ?_, rfl⟩
    · dsimp [contourAngle] at hθ
      norm_num
      linarith [hθ.1, Real.pi_pos]
    · norm_num
      linarith [hθ.2, Real.pi_pos]
  · intro t ht
    have ht1 : 1 < t := by linarith [le_max_right (max R S) 1]
    have htS : S < t := by linarith [(le_max_right R S).trans (le_max_left (max R S) 1)]
    apply hB
    refine ⟨t ^ 2, 0, by nlinarith, ?_, ?_, ?_⟩
    · norm_num
      linarith [Real.pi_pos]
    · norm_num
      linarith [Real.pi_pos]
    · simp [ray]

def contourAnalyticRadius : ℝ := Classical.choose exists_contour_analytic_radius

lemma contourAnalyticRadius_spec :
    1 < contourAnalyticRadius ∧
      (∀ t θ : ℝ, contourAnalyticRadius ≤ t → θ ∈ Icc contourAngle 0 →
        AnalyticAt ℂ (family 0) ((ray θ t) ^ 2)) ∧
      (∀ t : ℝ, contourAnalyticRadius ≤ t → AnalyticAt ℂ (family 1) ((t ^ 2 : ℝ) : ℂ)) :=
  Classical.choose_spec exists_contour_analytic_radius

def coefficientIntegrand (g : ℕ) (z : ℂ) : ℂ := z ^ (5 * g - 2) * family 0 (z ^ 2)

def coefficientArc (g : ℕ) (r : ℝ) : ℂ :=
  polarArcIntegral (coefficientIntegrand g) r contourAngle 0

lemma coefficientIntegrand_analytic {r θ : ℝ} (hr : contourAnalyticRadius ≤ r)
    (hθ : θ ∈ Icc contourAngle 0) (g : ℕ) :
    AnalyticAt ℂ (coefficientIntegrand g) (ray θ r) :=
  by
    have hp : AnalyticAt ℂ (fun z : ℂ => z ^ (5 * g - 2)) (ray θ r) := analyticAt_id.pow _
    have hq : AnalyticAt ℂ (fun z : ℂ => family 0 (z ^ 2)) (ray θ r) :=
      (contourAnalyticRadius_spec.2.1 r θ hr hθ).comp
        (f := fun z : ℂ => z ^ 2) (analyticAt_id.pow 2)
    exact hp.mul hq

/-- Actual analyticity on the whole compact log-polar rectangle supplies
Cauchy's theorem, with no contour identity premise. -/
lemma coefficientIntegrand_rectangle {ρ R : ℝ} (hρ : contourAnalyticRadius ≤ ρ) (hR : ρ ≤ R)
    (g : ℕ) : DifferentiableOn ℂ (coefficientIntegrand g)
      (Complex.exp '' Complex.Rectangle
        ((Real.log ρ : ℂ) + (contourAngle : ℂ) * I) (Real.log R : ℂ)) := by
  have hρpos : 0 < ρ := (by linarith [contourAnalyticRadius_spec.1] : 0 < contourAnalyticRadius)
    |>.trans_le hρ
  have hlog : Real.log ρ ≤ Real.log R := Real.log_le_log hρpos hR
  rintro z ⟨w, hw, rfl⟩
  have hwrange : w.re ∈ uIcc (Real.log ρ) (Real.log R) := by
    simpa only [Set.mem_preimage, add_re, ofReal_re, mul_re, ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_self, add_zero] using hw.1
  rw [uIcc_of_le hlog] at hwrange
  have hwi : w.im ∈ Icc contourAngle 0 := by
    simpa only [Set.mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
      mul_one, mul_zero, zero_add, add_zero, uIcc_of_le (show contourAngle ≤ 0 by
        unfold contourAngle; linarith [Real.pi_pos])] using hw.2
  have hrad : contourAnalyticRadius ≤ Real.exp w.re := by
    calc
      _ ≤ ρ := hρ
      _ = Real.exp (Real.log ρ) := (Real.exp_log hρpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hwrange.1
  rw [exp_eq_ray]
  exact (coefficientIntegrand_analytic hrad hwi g).differentiableAt.differentiableWithinAt

end WP.Analysis.PainleveContourActual
