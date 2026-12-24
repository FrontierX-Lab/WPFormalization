import Papers.WP.Proof.HigherOrder.V5GaussianActualFixedCG2

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

def gaussianSingleSourceFamily (L : ℕ → ℂ → ℂ) (s : ℕ) (j : ℕ) (z : ℂ) : ℂ :=
  if j=0 then L s z else 0

lemma gaussian_single_source_zero (L : ℕ → ℂ → ℂ) (s : ℕ) : gaussianSingleSourceFamily L s 0=L s := rfl

lemma gaussian_single_source_nonzero (L : ℕ → ℂ → ℂ) (s j : ℕ) (hj : j ≠ 0) :
    gaussianSingleSourceFamily L s j=(fun _ => 0) := by funext z; exact ite_eq_right hj

lemma gaussian_single_transformed_family (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ) (s j : ℕ) :
    gaussianTransformedAmplitude (gaussianSingleSourceFamily L s) D j=
      (fun v => if j=0 then gaussianTransformedAmplitude L D s v else 0) := by
  funext v
  by_cases hj : j=0
  · subst j
    rfl
  · simp only [gaussianTransformedAmplitude,gaussianPremorseAmplitude,
      gaussianSingleSourceFamily,ite_eq_right hj,mul_zero,zero_mul]

lemma gaussian_single_source_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (s : ℕ) :
    (∀ j, AnalyticOnNhd ℂ (gaussianSingleSourceFamily L s j) Ω) ∧
    (∀ j, AnalyticOnNhd ℂ (gaussianTransformedAmplitude (gaussianSingleSourceFamily L s) D j)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) := by
  constructor
  · intro j
    by_cases hj : j=0
    · subst j
      exact hL s
    · rw [gaussian_single_source_nonzero L s j hj]
      exact analyticOnNhd_const
  · intro j
    rw [gaussian_single_transformed_family]
    by_cases hj : j=0
    · simpa only [ite_eq_left hj] using hT s
    · simpa only [ite_eq_right hj] using (analyticOnNhd_const (v := (0:ℂ)))

lemma gaussian_single_source_raw_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (s : ℕ) (M : ℝ)
    (hraw : rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal M) :
    ∀ j, rawGaussianAmplitudeNorm (gaussianSingleSourceFamily L s) D j ≤
      ENNReal.ofReal (M*1^j*(j.factorial:ℝ)) := by
  intro j
  by_cases hj : j=0
  · subst j
    simpa [rawGaussianAmplitudeNorm,gaussian_single_transformed_family] using hraw
  · unfold rawGaussianAmplitudeNorm
    apply iSup_le
    intro Y
    apply iSup_le
    intro _hY
    apply iSup_le
    intro w
    apply iSup_le
    intro _hw
    simp only [gaussian_single_transformed_family,ite_eq_right hj,norm_zero,ENNReal.ofReal_zero]
    exact bot_le

lemma gaussian_single_source_premorse_integral (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (s : ℕ) (h τ : ℝ) (J : ℕ) (Y : ℂ) :
    premorseIntegral (gaussianSingleSourceFamily L s) D h τ J Y=singlePremorseIntegral L D h τ s Y := by
  unfold premorseIntegral singlePremorseIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro u _hu
  dsimp only
  apply congrArg (fun v : ℂ => Complex.exp ((h:ℂ)*D.phase (Y,(u:ℂ)))*v)
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero,one_mul]
    rfl
  · intro j _hj hj0
    simp only [gaussianPremorseAmplitude,gaussianSingleSourceFamily,ite_eq_right hj0,mul_zero]
  · simp

lemma gaussian_single_source_numerator (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (s n : ℕ) (Y : ℂ) :
    gaussianNumeratorCoefficient (gaussianSingleSourceFamily L s) D n Y=
      iteratedDeriv (2*n) (fun w => gaussianTransformedAmplitude L D s (Y,w)) 0/
        ((2:ℂ)^n*(n.factorial:ℂ)) := by
  rw [gaussian_numerator_eq_model_coefficient]
  have hf : (fun j w => gaussianTransformedAmplitude (gaussianSingleSourceFamily L s) D j (Y,w))=
      gaussianSingleAmplitudeFamily (fun w => gaussianTransformedAmplitude L D s (Y,w)) := by
    funext j w
    rw [gaussian_single_transformed_family]
    rfl
  rw [hf,gaussian_single_model_coefficient]

end WP.HigherOrder.V5
