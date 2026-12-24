import Papers.WP.Proof.Geometry.HyperbolicDirichletInteriors

noncomputable section
open scoped UpperHalfPlane
open Set Metric

namespace WP.Geometry.HyperbolicDirichlet

theorem distancePolynomial_centered (o s z : ℍ) :
    distancePolynomial o s z =
      s.im * ((z.re - o.re) ^ 2 + o.im ^ 2) -
      o.im * ((z.re - s.re) ^ 2 + s.im ^ 2) - (o.im - s.im) * z.im ^ 2 := by
  dsimp only [distancePolynomial]
  ring

theorem square_bound_of_strip (x T : ℝ) (hT : 0 ≤ T) (hx : |x| ≤ T / 2) :
    x ^ 2 ≤ (T / 2) ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg x) (div_nonneg hT (by norm_num))).mpr hx
  simpa only [sq_abs] using h

/-- Uniform domination of every lower-height site, with no bound on its
horizontal coordinate and with the original hyperbolic distance. -/
theorem dist_le_lower_height (z o s : ℍ) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hs : s.im ≤ o.im - δ) (hx : |z.re - o.re| ≤ T / 2)
    (hy : o.im * ((T / 2) ^ 2 + o.im ^ 2) ≤ δ * z.im ^ 2) :
    dist z o ≤ dist z s := by
  rw [dist_le_iff_distancePolynomial_nonpos, distancePolynomial_centered]
  have hxs := square_bound_of_strip (z.re - o.re) T hT hx
  have hC : 0 ≤ (T / 2) ^ 2 + o.im ^ 2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hxs (o.im ^ 2)) s.im_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (show s.im ≤ o.im by linarith) hC
  have h₃ := mul_le_mul_of_nonneg_right (show δ ≤ o.im - s.im by linarith)
    (sq_nonneg z.im)
  have h₄ : 0 ≤ o.im * ((z.re - s.re) ^ 2 + s.im ^ 2) := by positivity
  nlinarith only [h₁, h₂, h₃, h₄, hy]

/-- A higher-height witness in one real period beats the original center
uniformly over its parabolic strip at sufficiently large actual height. -/
theorem dist_higher_height_lt (z o s : ℍ) (T : ℝ) (hT : 0 ≤ T)
    (hx : |z.re - o.re| ≤ T / 2)
    (hsx : o.re ≤ s.re ∧ s.re ≤ o.re + T)
    (hy : o.im * ((3 * T / 2) ^ 2 + s.im ^ 2) < (s.im - o.im) * z.im ^ 2) :
    dist z s < dist z o := by
  apply lt_of_not_ge
  rw [dist_le_iff_distancePolynomial_nonpos, distancePolynomial_centered]
  intro hp
  have hzxs : |z.re - s.re| ≤ 3 * T / 2 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith [hsx.1, hsx.2]
  have hsq : (z.re - s.re) ^ 2 ≤ (3 * T / 2) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3 * T / 2)).mpr hzxs
    simpa only [sq_abs] using h
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hsq (s.im ^ 2)) o.im_pos.le
  have h₂ : 0 ≤ s.im * ((z.re - o.re) ^ 2 + o.im ^ 2) := by positivity
  nlinarith only [hp, h₁, h₂, hy]

/-- A maximal-height site beyond the two neighbouring periods cannot defeat
the center inside the original half-period strip. -/
theorem dist_le_far_same_height (z o s : ℍ) (T : ℝ)
    (hs : s.im = o.im) (hx : |z.re - o.re| ≤ T / 2)
    (hfar : T ≤ |s.re - o.re|) : dist z o ≤ dist z s := by
  rw [dist_le_iff_distancePolynomial_nonpos, distancePolynomial_centered, hs]
  have hsq : (z.re - o.re) ^ 2 ≤ (z.re - s.re) ^ 2 := by
    rw [abs_le] at hx
    rcases le_abs.mp hfar with hleft | hright
    · nlinarith only [hx.1, hx.2, hleft]
    · nlinarith only [hx.1, hx.2, hright]
  have h := mul_le_mul_of_nonneg_left hsq o.im_pos.le
  nlinarith only [h]

/-- A simple explicit threshold giving the needed quadratic growth. -/
theorem ratio_lt_square (A δ y : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hy : 1 + A / δ < y) : A < δ * y ^ 2 := by
  have hratio : 0 ≤ A / δ := div_nonneg hA hδ.le
  have hy1 : 1 < y := by linarith
  have hsq : A / δ < y ^ 2 := by nlinarith only [hy, hy1]
  simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hsq

end WP.Geometry.HyperbolicDirichlet
