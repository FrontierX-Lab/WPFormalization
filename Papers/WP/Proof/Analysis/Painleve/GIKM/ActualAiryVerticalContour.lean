import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualAiryFourRayJumps
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Actual deformation of the SAME two-ray Airy integral to its shifted vertical contour. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.ActualAiry
open Complex Set Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

def airyContourDensity (n : ℕ) (z t : ℂ) : ℂ :=
  (-t) ^ n * exp (t ^ 3 / 3 - z * t)

def airyVerticalKernel (n : ℕ) (s : ℂ) (v : ℝ) : ℂ :=
  (-(s + (v : ℂ) * I)) ^ n * exp (-s * (v : ℂ) ^ 2 - (v : ℂ) ^ 3 / 3 * I)

lemma airyContourDensity_entire (n : ℕ) (z : ℂ) :
    Differentiable ℂ (airyContourDensity n z) := by
  unfold airyContourDensity
  fun_prop

lemma airyContourDensity_primitive (n : ℕ) (z : ℂ) :
    ∃ P : ℂ → ℂ, ∀ t, HasDerivAt P (airyContourDensity n z t) t := by
  obtain ⟨P, hP⟩ := convex_univ.exists_forall_hasDerivWithinAt
    (airyContourDensity_entire n z).differentiableOn
  exact ⟨P, fun t => (hP t (mem_univ t)).hasDerivAt (by simp)⟩

lemma airyContourDensity_ray {α : ℂ} (hc : α ^ 3 = -1) (n : ℕ) (z : ℂ) (r : ℝ) :
    α * airyContourDensity n z (α * r) = airyMomentKernel α n z r := by
  have he : (α * (r : ℂ)) ^ 3 / 3 - z * (α * r) = -(r : ℂ) ^ 3 / 3 - z * α * r := by
    rw [mul_pow, hc]
    ring
  simp only [airyContourDensity, airyMomentKernel, he]
  ring

lemma airyPrimitive_ray_tendsto {P : ℂ → ℂ} {n : ℕ} {z α : ℂ}
    (hP : ∀ t, HasDerivAt P (airyContourDensity n z t) t)
    (hα : ‖α‖ = 1) (hc : α ^ 3 = -1) :
    Tendsto (fun r : ℝ => P (α * r)) atTop (𝓝 (airyMoment α n z + P 0)) := by
  have hd (r : ℝ) : HasDerivAt (fun u : ℝ => P (α * u))
      (airyMomentKernel α n z r) r := by
    have hh := (hP (α * r)).scomp r ((hasDerivAt_id r).ofReal_comp.const_mul α)
    convert! hh using 1
    simpa using (airyContourDensity_ray hc n z r).symm
  have he (r : ℝ) : (∫ u in (0 : ℝ)..r, airyMomentKernel α n z u) = P (α * r) - P 0 := by
    simpa only [ofReal_zero, mul_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hd u) ((airyMomentKernel_continuous α n z).intervalIntegrable 0 r)
  have hi := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (airyMoment_integrable hα n z) tendsto_id).add_const (P 0)
  apply hi.congr'
  exact Eventually.of_forall (fun r => by dsimp only [id]; rw [he]; simp)

lemma airyContourDensity_horizontal_bound (n : ℕ) (z : ℂ) {a r x y : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hxa : a ≤ x) (hxr : x ≤ r / 2)
    (hy : y ^ 2 = 3 * r ^ 2 / 4) :
    ‖airyContourDensity n z ((x : ℂ) + y * I)‖ ≤
      r ^ n * Real.exp (-(2 / 3 : ℝ) * a * r ^ 2 + ‖z‖ * r) := by
  have hx : 0 ≤ x := ha.le.trans hxa
  have ht : ‖(x : ℂ) + y * I‖ ≤ r := by
    have hs : ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [normSq_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, add_zero,
        add_im, ofReal_im, mul_im, I_im, mul_one, zero_add]
      ring
    nlinarith [sq_nonneg (r / 2 - x)]
  have he : (((x : ℂ) + y * I) ^ 3 / 3 - z * ((x : ℂ) + y * I)).re ≤
      -(2 / 3 : ℝ) * a * r ^ 2 + ‖z‖ * r := by
    have hz : -(z * ((x : ℂ) + y * I)).re ≤ ‖z‖ * r := by
      have hh := re_le_norm (-(z * ((x : ℂ) + y * I)))
      rw [norm_neg, norm_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg z))
    have hx2 : x ^ 2 ≤ r ^ 2 / 4 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 hx
    have har := mul_le_mul_of_nonneg_right hxa (sq_nonneg r)
    norm_num [pow_succ, mul_re, mul_im, div_re] at hz ⊢
    nlinarith
  rw [airyContourDensity, norm_mul, norm_pow, norm_neg, norm_exp]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht n) (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le (pow_nonneg hr n)

lemma airyPrimitive_horizontal_bound {P : ℂ → ℂ} {n : ℕ} {z : ℂ}
    (hP : ∀ t, HasDerivAt P (airyContourDensity n z t) t) {a r y : ℝ}
    (ha : 0 < a) (har : a ≤ r / 2) (hy : y ^ 2 = 3 * r ^ 2 / 4) :
    ‖P ((r / 2 : ℝ) + (y : ℂ) * I) - P ((a : ℂ) + y * I)‖ ≤
      (r ^ n * Real.exp (-(2 / 3 : ℝ) * a * r ^ 2 + ‖z‖ * r)) * r := by
  have hr : 0 ≤ r := by linarith
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => P ((u : ℂ) + y * I))
      (airyContourDensity n z ((x : ℂ) + y * I)) x := by
    have hh := (hP ((x : ℂ) + y * I)).scomp x
      ((hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * I))
    convert! hh using 1
    simp
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => airyContourDensity_horizontal_bound n z ha hr hx.1 hx.2.le hy)
    (r / 2) (right_mem_Icc.mpr har)
  apply hh.trans
  exact mul_le_mul_of_nonneg_left (by linarith : r / 2 - a ≤ r)
    (mul_nonneg (pow_nonneg hr n) (Real.exp_pos _).le)

lemma airyPolynomialGaussian_tendsto {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * Real.exp (-b * r ^ 2)) atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n : ℝ)).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num :
      -(1 / 2 : ℝ) < 0)))
  simpa only [Real.rpow_natCast, neg_mul] using hh

lemma airyConnectorMajorant_tendsto {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℂ) :
    Tendsto (fun r : ℝ =>
      (r ^ n * Real.exp (-(2 / 3 : ℝ) * a * r ^ 2 + ‖z‖ * r)) * r) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (airyPolynomialGaussian_tendsto (by positivity : 0 < a / 3) (n + 1))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (3 * ‖z‖ / a)] with r hr hz
    have hm : 3 * ‖z‖ ≤ r * a := (div_le_iff₀ ha).mp hz
    have hmul := mul_le_mul_of_nonneg_right hm hr
    rw [pow_succ]
    calc
      _ = (r ^ n * r) * Real.exp (-(2 / 3 : ℝ) * a * r ^ 2 + ‖z‖ * r) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr n) hr)
        apply Real.exp_le_exp.mpr
        nlinarith

lemma airyPrimitive_connector_tendsto {P : ℂ → ℂ} {n : ℕ} {z : ℂ}
    (hP : ∀ t, HasDerivAt P (airyContourDensity n z t) t) {a : ℝ} (ha : 0 < a)
    (ε : ℝ) (he : ε ^ 2 = 1) :
    Tendsto (fun r : ℝ => P ((r / 2 : ℝ) + ((ε * Real.sqrt 3 * r / 2 : ℝ) : ℂ) * I) -
      P ((a : ℂ) + ((ε * Real.sqrt 3 * r / 2 : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (airyConnectorMajorant_tendsto ha n z)
  filter_upwards [eventually_ge_atTop (2 * a)] with r hr
  apply airyPrimitive_horizontal_bound hP ha (by linarith)
  rw [div_pow, mul_pow, mul_pow, he, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

lemma airyVerticalExponent_re (s : ℂ) (v : ℝ) :
    (-s * (v : ℂ) ^ 2 - (v : ℂ) ^ 3 / 3 * I).re = -s.re * v ^ 2 := by
  simp [← Complex.ofReal_pow, mul_re]

lemma airyVerticalKernel_integrable_zero {s : ℂ} (hs : 0 < s.re) :
    Integrable (airyVerticalKernel 0 s) := by
  apply (integrable_exp_neg_mul_sq hs).mono' (by unfold airyVerticalKernel; fun_prop)
  filter_upwards with v
  simp only [airyVerticalKernel, pow_zero, one_mul, norm_exp]
  apply le_of_eq
  congr 1
  exact airyVerticalExponent_re s v

lemma airyVerticalKernel_integrable_one {s : ℂ} (hs : 0 < s.re) :
    Integrable (airyVerticalKernel 1 s) := by
  have h0 := integrable_exp_neg_mul_sq hs
  have h1 := integrable_mul_exp_neg_mul_sq hs
  apply ((h0.const_mul ‖s‖).add h1.norm).mono' (by unfold airyVerticalKernel; fun_prop)
  filter_upwards with v
  have he : ‖exp (-s * (v : ℂ) ^ 2 - (v : ℂ) ^ 3 / 3 * I)‖ = Real.exp (-s.re * v ^ 2) := by
    rw [norm_exp]
    congr 1
    exact airyVerticalExponent_re s v
  simp only [airyVerticalKernel, pow_one, norm_mul, norm_neg, he]
  have ht : ‖s + (v : ℂ) * I‖ ≤ ‖s‖ + |v| := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] using
      norm_add_le s ((v : ℂ) * I)
  simpa only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), add_mul] using
    mul_le_mul_of_nonneg_right ht (Real.exp_pos (-s.re * v ^ 2)).le

lemma airyContourDensity_vertical (n : ℕ) (s : ℂ) (v : ℝ) :
    airyContourDensity n (s ^ 2) (s + (v : ℂ) * I) =
      exp (-(2 / 3 : ℂ) * s ^ 3) * airyVerticalKernel n s v := by
  have he : (s + (v : ℂ) * I) ^ 3 / 3 - s ^ 2 * (s + (v : ℂ) * I) =
      -(2 / 3 : ℂ) * s ^ 3 + (-s * (v : ℂ) ^ 2 - (v : ℂ) ^ 3 / 3 * I) := by
    calc
      _ = -(2 / 3 : ℂ) * s ^ 3 - s * (v : ℂ) ^ 2 - (v : ℂ) ^ 3 / 3 * I := by
        linear_combination (3 * s * (v : ℂ) ^ 2 + (v : ℂ) ^ 3 * I) / 3 * I_sq
      _ = _ := by ring
  simp only [airyContourDensity, airyVerticalKernel, he, exp_add]
  ring

lemma airyComplex_shift (s : ℂ) (y : ℝ) :
    s + (((y - s.im : ℝ) : ℂ) * I) = (s.re : ℂ) + (y : ℂ) * I := by
  apply Complex.ext <;> simp [mul_re, mul_im]

lemma airyVertical_moment (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : n = 0 ∨ n = 1) :
    airyMoment airyPlusRay n (s ^ 2) - airyMoment airyMinusRay n (s ^ 2) =
      exp (-(2 / 3 : ℂ) * s ^ 3) * I * ∫ v : ℝ, airyVerticalKernel n s v := by
  obtain ⟨P, hP⟩ := airyContourDensity_primitive n (s ^ 2)
  have htop (r : ℝ) : airyPlusRay * (r : ℂ) =
      ((r / 2 : ℝ) : ℂ) + ((Real.sqrt 3 * r / 2 : ℝ) : ℂ) * I := by
    rw [airyPlusRay_explicit]
    push_cast
    ring
  have hbot (r : ℝ) : airyMinusRay * (r : ℂ) =
      ((r / 2 : ℝ) : ℂ) + ((-Real.sqrt 3 * r / 2 : ℝ) : ℂ) * I := by
    rw [airyMinusRay_explicit]
    push_cast
    ring
  let b : ℝ → ℝ := fun r => Real.sqrt 3 * r / 2 - s.im
  let a : ℝ → ℝ := fun r => -Real.sqrt 3 * r / 2 - s.im
  have hp : Tendsto (fun r : ℝ => P (s + (b r : ℂ) * I)) atTop
      (𝓝 (airyMoment airyPlusRay n (s ^ 2) + P 0)) := by
    have hh := (airyPrimitive_ray_tendsto hP airyPlusRay_norm airyPlusRay_cube).sub
      (airyPrimitive_connector_tendsto hP hs 1 (by norm_num))
    convert! hh using 1
    · funext r
      rw [htop]
      dsimp only [b]
      rw [airyComplex_shift]
      simp
    · simp
  have hm : Tendsto (fun r : ℝ => P (s + (a r : ℂ) * I)) atTop
      (𝓝 (airyMoment airyMinusRay n (s ^ 2) + P 0)) := by
    have hh := (airyPrimitive_ray_tendsto hP airyMinusRay_norm airyMinusRay_cube).sub
      (airyPrimitive_connector_tendsto hP hs (-1) (by norm_num))
    convert! hh using 1
    · funext r
      rw [hbot]
      dsimp only [a]
      rw [airyComplex_shift]
      simp
    · simp
  have hint : Integrable (airyVerticalKernel n s) := by
    rcases hn with rfl | rfl
    · exact airyVerticalKernel_integrable_zero hs
    · exact airyVerticalKernel_integrable_one hs
  have hd (v : ℝ) : HasDerivAt (fun u : ℝ => P (s + (u : ℂ) * I))
      (exp (-(2 / 3 : ℂ) * s ^ 3) * I * airyVerticalKernel n s v) v := by
    have hh := (hP (s + (v : ℂ) * I)).scomp v
      (((hasDerivAt_id v).ofReal_comp.mul_const I).const_add s)
    convert! hh using 1
    simp only [smul_eq_mul, ofReal_one, one_mul, airyContourDensity_vertical]
    ring
  have hFTC (r : ℝ) : (∫ v in a r..b r,
      exp (-(2 / 3 : ℂ) * s ^ 3) * I * airyVerticalKernel n s v) =
        P (s + (b r : ℂ) * I) - P (s + (a r : ℂ) * I) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    exact (hint.const_mul _).intervalIntegrable
  have hsq : 0 < Real.sqrt 3 / 2 := by positivity
  have hb : Tendsto b atTop atTop := by
    convert! tendsto_atTop_add_const_right atTop (-s.im) (tendsto_id.const_mul_atTop hsq) using 1
    funext r
    dsimp only [b, id]
    ring
  have ha : Tendsto a atTop atBot := by
    convert! tendsto_atBot_add_const_right atTop (-s.im)
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hsq)) using 1
    funext r
    dsimp only [a, id]
    ring
  have hlim := (intervalIntegral_tendsto_integral (hint.const_mul
    (exp (-(2 / 3 : ℂ) * s ^ 3) * I)) ha hb).congr'
      (Eventually.of_forall hFTC)
  have he := tendsto_nhds_unique hlim (hp.sub hm)
  rw [integral_const_mul] at he
  linear_combination -he

/-- Equality for the SAME original two-ray integral; the vertical contour is not assumed. -/
theorem actualAi_vertical_sqr (s : ℂ) (hs : 0 < s.re) :
    actualAi (s ^ 2) = exp (-(2 / 3 : ℂ) * s ^ 3) / (2 * Real.pi) *
      ∫ v : ℝ, airyVerticalKernel 0 s v := by
  rw [actualAi, airyVertical_moment s hs 0 (Or.inl rfl)]
  field_simp

/-- The derivative is the SAME derivative of the two-ray integral. -/
theorem actualAiPrime_vertical_sqr (s : ℂ) (hs : 0 < s.re) :
    actualAiPrime (s ^ 2) = exp (-(2 / 3 : ℂ) * s ^ 3) / (2 * Real.pi) *
      ∫ v : ℝ, airyVerticalKernel 1 s v := by
  rw [actualAiPrime, airyVertical_moment s hs 1 (Or.inr rfl)]
  field_simp

end WP.Analysis.ActualAiry
