import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelPairForcing

/-! The exact cutoff equation for the previously constructed Borel primitive on the positive
real axis. This only changes variables and splits actual segment integrals. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

/-- The original primitive obeys the actual pair Volterra equation on the positive real segment.
No local expansion, integral-equation solution, or uniqueness statement is assumed. -/
theorem nativeBorelLocalQ_real_cutoff_equation {ρ x : ℝ}
    (hρ : 0 < ρ) (hρquarter : ρ < 1 / 4) (hx : 0 < x) (hxρ : x ≤ ρ) :
    (2 - (x : ℂ)) * ((x : ℂ) * deriv nativeBorelLocalQ x -
      (1 / 2 : ℂ) * nativeBorelLocalQ x) =
      nativeBorelPairForcing ρ x -
        complexSegmentIntegral
          (fun s => nativeBorelPairKernel (s - (x : ℂ)) * nativeBorelLocalQ s)
          (ρ : ℂ) (x : ℂ) -
        ((x : ℂ) / 2) * nativeBorelLocalQ x := by
  let f : ℂ → ℂ := fun s => nativeBorelPairKernel (s - (x : ℂ)) * nativeBorelLocalQ s
  let U : Set ℂ := ball (1 : ℂ) 1 ∩ ball (x : ℂ) 1
  have hUopen : IsOpen U := isOpen_ball.inter isOpen_ball
  have hUcv : Convex ℝ U := (convex_ball (1 : ℂ) 1).inter (convex_ball (x : ℂ) 1)
  have hreal (y : ℝ) (hy : 0 < y) (hyhalf : y ≤ 1 / 2) : (y : ℂ) ∈ U := by
    constructor
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hxU : (x : ℂ) ∈ U := hreal x hx (by linarith)
  have hρU : (ρ : ℂ) ∈ U := hreal ρ hρ (by linarith)
  have hhalfU : (1 / 2 : ℂ) ∈ U := by
    simpa using hreal (1 / 2) (by norm_num) le_rfl
  have hQmem {s : ℂ} (hs : s ∈ U) : 1 - s ∈ borelSlit := by
    apply unit_ball_subset_borelSlit
    rw [mem_ball, dist_zero_right, norm_sub_rev]
    simpa only [mem_ball, dist_eq_norm] using hs.1
  have hKmem {s : ℂ} (hs : s ∈ U) : s - (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hs.2
  have hK : AnalyticOnNhd ℂ (fun s => nativeBorelPairKernel (s - (x : ℂ))) U := by
    intro s hs
    exact (nativeBorelPairKernel_analytic_unitBall _ (hKmem hs)).comp
      (f := fun z : ℂ => z - (x : ℂ)) (x := s)
      (show AnalyticAt ℂ (fun z : ℂ => z - (x : ℂ)) s from
        analyticAt_id.sub analyticAt_const)
  have hQ : AnalyticOnNhd ℂ nativeBorelLocalQ U := by
    intro s hs
    exact (nativeBorelPrimitiveQ_analytic _ (hQmem hs)).comp
      (analyticAt_const.sub analyticAt_id)
  have hf : AnalyticOnNhd ℂ f U := hK.mul hQ
  have htriangle := complexSegmentIntegral_triangle hUcv hUopen hf hxU hhalfU hρU
  have hreturn := complexSegmentIntegral_triangle hUcv hUopen hf hxU hρU hxU
  have hzero : complexSegmentIntegral f (x : ℂ) (x : ℂ) = 0 := by
    simp only [complexSegmentIntegral, sub_self, zero_mul]
  rw [hzero] at hreturn
  have href := complexSegmentIntegral_reflection f (1 : ℂ) (1 / 2) (1 - (x : ℂ))
  have he : (fun s => f (1 - s)) =
      (fun s => (deriv slitBorelH (1 - (x : ℂ) - s) - 1) * nativeBorelPrimitiveQ s) := by
    funext s
    dsimp only [f, nativeBorelPairKernel, nativeBorelLocalQ]
    rw [show (1 : ℂ) - (1 - s) = s by ring,
      show (1 : ℂ) - s - (x : ℂ) = 1 - (x : ℂ) - s by ring]
  rw [he, show (1 : ℂ) - (1 - (x : ℂ)) = (x : ℂ) by ring,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at href
  have hmain := nativeBorelLocalQ_euler_equation (z := (x : ℂ)) (hQmem hxU)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; linarith)
  rw [href] at hmain
  change (2 - (x : ℂ)) * ((x : ℂ) * deriv nativeBorelLocalQ x -
      (1 / 2 : ℂ) * nativeBorelLocalQ x) =
    nativeBorelLocalForcing (1 - (x : ℂ)) - complexSegmentIntegral f (1 / 2) (ρ : ℂ) -
      complexSegmentIntegral f (ρ : ℂ) (x : ℂ) -
        ((x : ℂ) / 2) * nativeBorelLocalQ x
  linear_combination hmain + htriangle + hreturn

end WP.Analysis.PainleveBorel
