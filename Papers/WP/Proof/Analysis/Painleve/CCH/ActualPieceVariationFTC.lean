import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPicardFuchs

/-! Real-parameter compact differentiation and the actual-piece variation FTC.
No root-free contour, closed lift, or invariant period is postulated here. -/
noncomputable section
namespace WP.Analysis.PainleveNativeContourVariation
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

def contourWeight (x : ℝ) : ℝ := Real.sin (Real.pi * x / 2) ^ 2

lemma contourWeight_mem (x : ℝ) : contourWeight x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact sq_nonneg _
  · unfold contourWeight
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2),
      sq_nonneg (Real.cos (Real.pi * x / 2))]

lemma contourWeight_zero : contourWeight 0 = 0 := by simp [contourWeight]
lemma contourWeight_one : contourWeight 1 = 1 := by
  simp [contourWeight, Real.sin_pi_div_two]
lemma contourWeight_differentiable : Differentiable ℝ contourWeight := by
  unfold contourWeight
  fun_prop

/-- This parameter is real and the integrand is complex valued. -/
lemma hasDerivAt_real_unitIntegral {F G : ℝ → ℝ → ℂ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ x t : ℝ, HasDerivAt (fun y => F y t) (G x t) x) (x : ℝ) :
    HasDerivAt (fun y => ∫ t : ℝ in (0 : ℝ)..1, F y t)
      (∫ t : ℝ in (0 : ℝ)..1, G x t) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn hG.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (s := Metric.ball x 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds x (by norm_num)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards with y using
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply ae_of_all
    intro t ht y hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht'⟩
  · exact ae_of_all _ fun t _ y _ => hd y t

/-- The parameter derivative is a true endpoint flux, obtained by two FTCs. -/
theorem actualPieceVariation_hasDerivAt {F G B : ℝ → ℝ → ℂ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hl : ∀ x t : ℝ, HasDerivAt (fun y => F y t) (G x t) x)
    (hp : ∀ x t : ℝ, HasDerivAt (B x) (G x t) t) (x : ℝ) :
    HasDerivAt (fun y => ∫ t : ℝ in (0 : ℝ)..1, F y t) (B x 1 - B x 0) x := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp x t)
    ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
  simpa only [ht] using hasDerivAt_real_unitIntegral hF hG hl x

/-- Finite actual pieces close by a proved sum of endpoint fluxes. -/
theorem actualPiecesVariation_constant {ι : Type*} [Fintype ι]
    {F G B : ι → ℝ → ℝ → ℂ}
    (hF : ∀ i, Continuous (fun p : ℝ × ℝ => F i p.1 p.2))
    (hG : ∀ i, Continuous (fun p : ℝ × ℝ => G i p.1 p.2))
    (hl : ∀ i x t, HasDerivAt (fun y => F i y t) (G i x t) x)
    (hp : ∀ i x t, HasDerivAt (B i x) (G i x t) t)
    (hclosed : ∀ x, ∑ i, (B i x 1 - B i x 0) = 0) (x y : ℝ) :
    (∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i x t) =
      ∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i y t := by
  have hd (z : ℝ) : HasDerivAt (fun w => ∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i w t) 0 z := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      actualPieceVariation_hasDerivAt (hF i) (hG i) (hl i) (hp i) z)
    simpa only [hclosed z] using hh
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x y

/-- The two mixed coefficients agree as a consequence of the true square tangents. -/
lemma square_tangent_flux_coefficients {r rl rp ul up v q : ℂ} (hr : r ≠ 0)
    (hl : 2 * r * rl = q * ul) (hp : 2 * r * rp = q * up) :
    (rl * up + r * v = rp * ul + r * v) ∧
      (v * r - up * rl) / r ^ 2 = (v * r - ul * rp) / r ^ 2 := by
  have he : (2 * r) * (rl * up - rp * ul) = 0 := by
    linear_combination hl * up - hp * ul
  have hc : rl * up = rp * ul :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hr))
  constructor
  · rw [hc]
  · congr 1
    linear_combination -hc

/-- A derivative of the actual square fixes the root tangent, without a branch premise. -/
lemma actualRoot_square_tangent {u r : ℝ → ℂ} {s : ℂ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ r x)
    (hsquare : ∀ y, r y ^ 2 = nativeCubic (u y) s) :
    2 * r x * deriv r x = (u x ^ 2 + 2 * u x) * deriv u x := by
  have hR := hr.hasDerivAt.pow 2
  have hP : HasDerivAt (fun y => nativeCubic (u y) s)
      ((u x ^ 2 + 2 * u x) * deriv u x) x := by
    unfold nativeCubic
    convert (((hu.hasDerivAt.pow 3).div_const 3).add (hu.hasDerivAt.pow 2)).add_const s using 1
    ring
  have he := hR.unique (hP.congr_of_eventuallyEq (Eventually.of_forall hsquare))
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using he

end WP.Analysis.PainleveNativeContourVariation
