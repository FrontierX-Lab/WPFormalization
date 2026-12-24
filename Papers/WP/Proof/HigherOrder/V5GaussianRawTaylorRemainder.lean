import Papers.WP.Proof.HigherOrder.V5GaussianActualMoments

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

lemma gaussian_interval_weighted_integral_eq (f : ℝ → ℂ) (h τ : ℝ) (hτ : 0 ≤ τ) :
    (∫ w : ℝ in -τ..τ,Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*f w)=
    ∫ w : ℝ in Icc (-τ) τ,Real.exp (-(h/2)*w^2) • f w := by
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr hτ).trans hτ),←integral_Icc_eq_integral_Ioc]
  congr 1
  funext w
  rw [gaussian_complex_exponential_real]
  rfl

def gaussianTaylorRemainderBase (R : ℝ) : ℝ :=
  (2*Real.sqrt (4*Real.pi)+1)*(4/R^2+1)

lemma gaussian_taylor_remainder_base_ge_one (R : ℝ) : 1 ≤ gaussianTaylorRemainderBase R := by
  unfold gaussianTaylorRemainderBase
  have ha : 1 ≤ 2*Real.sqrt (4*Real.pi)+1 := by linarith only [Real.sqrt_nonneg (4*Real.pi)]
  have hb : 1 ≤ 4/R^2+1 := by linarith only [show 0 ≤ 4/R^2 by positivity]
  simpa only [one_mul] using mul_le_mul ha hb (by norm_num : (0:ℝ) ≤ 1) (by positivity)

lemma gaussian_actual_taylor_remainder (f : ℂ → ℂ) (R M τ h : ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (hτ : 0 < τ) (hτR : τ ≤ R/2) (hh : 0 < h)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hbound : ∀ z ∈ Metric.sphere (0:ℂ) R, ‖f z‖ ≤ M) (m : ℕ) (hm : 1 ≤ m) :
    ‖(Real.sqrt h/(2*Real.pi):ℂ)*∫ w : ℝ in -τ..τ,
      Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*(f w-gaussianTaylor f (2*m) w)‖ ≤
      (gaussianTaylorRemainderBase R)^m*(m.factorial:ℝ)/h^m*M := by
  have ht := gaussian_local_taylor_remainder_normalized f R M τ h hR hM hτ hτR hh hf hbound m
  rw [gaussian_interval_weighted_integral_eq _ h τ hτ.le,norm_mul]
  have hnorm : ‖(Real.sqrt h/(2*Real.pi):ℂ)‖=Real.sqrt h/(2*Real.pi) := by
    simp only [norm_div,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg h),
      Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
  rw [hnorm]
  have hfac : Real.sqrt h/(2*Real.pi) ≤ Real.sqrt h :=
    div_le_self (Real.sqrt_nonneg h) (by linarith only [Real.pi_gt_three])
  let A : ℝ := 2*Real.sqrt (4*Real.pi)+1
  let B : ℝ := 4/R^2+1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [Real.sqrt_nonneg (4*Real.pi)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAp : 2*Real.sqrt (4*Real.pi) ≤ A^m := by
    have hp := pow_le_pow_right₀ hA hm
    simp only [pow_one] at hp
    exact (by dsimp [A]; linarith only : 2*Real.sqrt (4*Real.pi) ≤ A).trans hp
  have hBp : (4/R^2)^m ≤ B^m := pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith only) m
  have hpow : (2*Real.sqrt (4*Real.pi))*(4/R^2)^m ≤ (gaussianTaylorRemainderBase R)^m := by
    exact (mul_le_mul hAp hBp (by positivity) (pow_nonneg (zero_le_one.trans hA) m)).trans_eq
      (by rw [←mul_pow]; rfl)
  calc _ ≤ Real.sqrt h*‖∫ w : ℝ in Icc (-τ) τ,Real.exp (-(h/2)*w^2) •
          (f (w:ℂ)-gaussianTaylor f (2*m) w)‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
       _ ≤ (2*M*Real.sqrt (4*Real.pi))*(4/R^2)^m*(m.factorial:ℝ)/h^m := ht
       _ = ((2*Real.sqrt (4*Real.pi))*(4/R^2)^m)*((m.factorial:ℝ)/h^m*M) := by ring
       _ ≤ (gaussianTaylorRemainderBase R)^m*((m.factorial:ℝ)/h^m*M) :=
         mul_le_mul_of_nonneg_right hpow (by positivity)
       _ = _ := by ring

/-- The raw-supremum weighted Taylor inequality uses its proved finiteness;
no toReal of an infinite raw supremum can silently become zero. -/
lemma gaussian_actual_raw_taylor_remainder (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (s : ℕ) (hfinite : rawGaussianAmplitudeNorm L D s ≠ ⊤)
    (Y : ℂ) (hY : Y ∈ D.domain) (τ h : ℝ) (hτ : 0 < τ) (hτR : τ ≤ D.radius/2)
    (hh : 0 < h) (m : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal ‖(Real.sqrt h/(2*Real.pi):ℂ)*∫ w : ℝ in -τ..τ,
      Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*
        (gaussianTransformedAmplitude L D s (Y,w)-
          gaussianTaylor (fun z => gaussianTransformedAmplitude L D s (Y,z)) (2*m) w)‖ ≤
      ENNReal.ofReal ((gaussianTaylorRemainderBase D.radius)^m*(m.factorial:ℝ)/h^m)*
        rawGaussianAmplitudeNorm L D s := by
  let M : ℝ := (rawGaussianAmplitudeNorm L D s).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hMraw : ENNReal.ofReal M=rawGaussianAmplitudeNorm L D s := ENNReal.ofReal_toReal hfinite
  have hr2 : D.radius < 2*D.radius := by linarith only [D.radius_pos]
  have hdiff : DifferentiableOn ℂ (fun w => gaussianTransformedAmplitude L D s (Y,w))
      (Metric.closedBall 0 D.radius) := by
    intro w hw
    have hwb : w ∈ Metric.ball (0:ℂ) (2*D.radius) := (Metric.closedBall_subset_ball hr2) hw
    exact (hT s (Y,w) ⟨hY,hwb⟩).curry_right.differentiableAt.differentiableWithinAt
  have hpoint : ∀ w ∈ Metric.sphere (0:ℂ) D.radius, ‖gaussianTransformedAmplitude L D s (Y,w)‖ ≤ M := by
    intro w hw
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    rw [hMraw]
    exact gaussian_transformed_norm_le_raw p Ω U S Bc Yc ν D L s Y hY w
      ((Metric.closedBall_subset_ball hr2) (Metric.sphere_subset_closedBall hw))
  have ht := gaussian_actual_taylor_remainder _ D.radius M τ h D.radius_pos hM hτ hτR hh hdiff hpoint m hm
  have hbase : 0 ≤ gaussianTaylorRemainderBase D.radius := zero_le_one.trans (gaussian_taylor_remainder_base_ge_one D.radius)
  apply (ENNReal.ofReal_le_ofReal ht).trans_eq
  rw [ENNReal.ofReal_mul (by positivity),hMraw]

end WP.HigherOrder.V5
