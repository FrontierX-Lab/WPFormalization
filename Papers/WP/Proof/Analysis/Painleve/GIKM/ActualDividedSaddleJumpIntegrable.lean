import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleRecessiveColumnBound
import Mathlib.MeasureTheory.Integral.Asymptotics

/-! The full original additive jump on the physical saddle line is integrable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set Matrix MeasureTheory PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralActual
open scoped Topology Matrix.Norms.Elementwise

theorem norm_branchGaugeInv_le_linear_radius {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖branchGaugeInv z‖ ≤ 2*‖infinityUnit‖*‖z‖ := by
  have hr := congrArg norm (branchRoot_sq z)
  have hq := congrArg norm (branchQuarter_sq z)
  rw [norm_pow] at hr hq
  have hr₁ : 1 ≤ ‖branchRoot z‖ := by nlinarith [norm_nonneg (branchRoot z)]
  have hq₁ : 1 ≤ ‖branchQuarter z‖ := by nlinarith [norm_nonneg (branchQuarter z)]
  have hqr : ‖branchQuarter z‖ ≤ ‖z‖ := by
    have h₁ : ‖branchQuarter z‖ ≤ ‖branchRoot z‖ := by nlinarith
    exact h₁.trans (by nlinarith)
  let D : Mat2 := !![(branchQuarter z)⁻¹,0;0,branchQuarter z]
  have hD : ‖D‖ ≤ ‖z‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg z)).mpr
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖(branchQuarter z)⁻¹‖ ≤ ‖z‖
      rw [norm_inv]
      exact (inv_le_one_of_one_le₀ hq₁).trans hz
    · simp [D]
    · simp [D]
    · exact hqr
  calc
    ‖branchGaugeInv z‖ = ‖infinityUnit * D‖ := rfl
    _ ≤ 2*‖infinityUnit‖*‖D‖ := mat2_norm_mul_le _ _
    _ ≤ _ := by gcongr

private theorem saddle_norm_quadratic_cocompact (a : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q in cocompact ℝ, ‖saddleContour a q‖ ≤ A*q^2 := by
  let endPoint := 3 * (a : ℂ) * ((saddleEndSlope : ℂ) - I)^2
  let A := ‖endPoint‖ + 1
  have hA : 0 < A := by positivity
  have he : ∀ᶠ q : ℝ in atTop, ‖saddleContour a q / (q : ℂ)^2‖ < A :=
    (saddleContour_ratio_tendsto a).norm.eventually (Iio_mem_nhds (lt_add_one ‖endPoint‖))
  have ht : ∀ᶠ q : ℝ in atTop, ‖saddleContour a q‖ ≤ A*q^2 := by
    filter_upwards [he,eventually_gt_atTop (0 : ℝ)] with q hq hp
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hq
    exact ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hq).le
  refine ⟨A,hA.le,?_⟩
  rw [cocompact_eq_atBot_atTop,eventually_sup]
  refine ⟨?_,ht⟩
  have hb := tendsto_neg_atBot_atTop.eventually ht
  filter_upwards [hb] with q hq
  simpa only [saddleContour_conj,Complex.norm_conj,neg_sq] using hq

private theorem saddle_oriented_jump_locallyIntegrable {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (i j : Fin 2) :
    LocallyIntegrable (fun q : ℝ => saddleContourDeriv a q * actualDividedSaddleAdditiveJump a x i j q) := by
  classical
  let f (k : ℤ) (q : ℝ) := saddleContourDeriv a q *
    (actualDividedSaddleBranch a x 0 (saddleContour a q) i j - actualDividedSaddleBranch a x k (saddleContour a q) i j)
  have hc (k : ℤ) : Continuous (f k) := by
    have h (l : ℤ) : Continuous (fun q : ℝ => actualDividedSaddleBranch a x l (saddleContour a q) i j) := by
      apply continuous_iff_continuousAt.mpr
      intro q
      have hf := (actualDividedSaddleBranch_analyticAt hx l (saddleContour_shift_slit ha q)).continuousAt.comp
        (saddleContour_continuous a).continuousAt
      exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hf
    exact (saddleContourDeriv_continuous a).mul ((h 0).sub (h k))
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hL : Integrable (f (-1)) (volume.restrict K) := (hc (-1)).continuousOn.integrableOn_compact hK
  have hR : Integrable (f 2) (volume.restrict K) := (hc 2).continuousOn.integrableOn_compact hK
  have hP := Integrable.piecewise (s := Iio (0 : ℝ)) measurableSet_Iio hL.integrableOn hR.integrableOn
  have hEq : (fun q : ℝ => saddleContourDeriv a q * actualDividedSaddleAdditiveJump a x i j q) =
      (Iio (0 : ℝ)).piecewise (f (-1)) (f 2) := by
    funext q
    by_cases hq : q < 0 <;> simp [piecewise,actualDividedSaddleAdditiveJump,f,hq]
  rw [hEq]
  exact hP

set_option maxHeartbeats 1100000 in
-- The estimate combines the exact matrix jump, the two angular tails and the physical line element.
/-- The literal whole-saddle additive Cauchy density is integrable, including
its actual oriented differential. The sole hypothesis on the Stokes data is
the original identity jump used in the deformed-frame construction. -/
theorem actual_divided_saddle_oriented_jump_integrable {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (i j : Fin 2) : Integrable (fun q : ℝ =>
      saddleContourDeriv a q * actualDividedSaddleAdditiveJump a x i j q) := by
  obtain ⟨C,hC,hColumn⟩ := physical_saddle_recessive_column_bound ha hx hZero
  obtain ⟨A,hA,hNorm⟩ := saddle_norm_quadratic_cocompact a
  let c := (144/5 : ℝ) * saddleScale a
  have hc : 0 < c := by positivity [saddleScale_pos ha]
  let g (q : ℝ) := q^5 * Real.exp (-c*q^2)
  have hG : Integrable g := by
    simpa only [g,show (5 : ℝ) = (5 : ℕ) by norm_num,Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq hc (show (-1 : ℝ) < 5 by norm_num)
  refine (saddle_oriented_jump_locallyIntegrable ha hx i j).integrable_of_isBigO_cocompact
    (Asymptotics.isBigO_iff.mpr ?_) (hG.integrableAtFilter _)
  let S := ‖actualPhysicalSaddleMultiplier x‖ + ‖(I : ℂ)‖
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ)^3)
  let B := 2*‖infinityUnit‖*(A+2*a)
  refine ⟨180*a*(S*(4*‖U‖*(C*A)*B)),?_⟩
  have hAbs := tendsto_norm_cocompact_atTop (E := ℝ)
  have hFar := hAbs.eventually (eventually_ge_atTop (max 1 (1/(6*a))))
  filter_upwards [hColumn,hNorm,hFar] with q hCol hQ hq
  change max 1 (1/(6*a)) ≤ ‖q‖ at hq
  rw [Real.norm_eq_abs] at hq
  have hq₁ : 1 ≤ |q| := (le_max_left _ _).trans hq
  have hq₂ : 1 ≤ q^2 := by rw [←sq_abs]; exact one_le_pow₀ hq₁
  let z := saddleContour a q
  let ξ := z + 2*(a : ℂ)
  let s := if q < 0 then actualPhysicalSaddleMultiplier x - I else actualPhysicalSaddleMultiplier x
  let F := actualCyclicUpperFrame 0 x z * saddleUpperEntry
  have hs : ‖s‖ ≤ S := by
    dsimp only [s,S]
    split_ifs
    · exact norm_sub_le _ _
    · exact le_add_of_nonneg_right (norm_nonneg _)
  have hξ₁ : 1 ≤ ‖ξ‖ := by
    have hIm : ‖z‖ ≤ ‖ξ‖ := by
      have hre := saddleContour_re_lower ha q
      rw [←sq_le_sq₀ (norm_nonneg z) (norm_nonneg ξ),Complex.sq_norm,Complex.sq_norm]
      simp only [Complex.normSq_apply,ξ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im]
      norm_num
      change a ≤ z.re at hre
      nlinarith [mul_nonneg ha.le (show 0 ≤ z.re from ha.le.trans hre)]
    have hL := saddleContour_norm_lower ha q
    have hq' := (div_le_iff₀ (show 0 < 6*a by positivity)).mp (show (1/(6*a) : ℝ) ≤ |q| from
      (le_max_right _ _).trans hq)
    have hq'' : 1 ≤ 6*a*|q| := by simpa only [mul_comm] using hq'
    exact hq''.trans (hL.trans hIm)
  have hξ₂ : ‖ξ‖ ≤ (A+2*a)*q^2 := by
    have h := norm_add_le z (2*(a : ℂ))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le] at h
    have hn : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hn] at h
    change ‖z‖ ≤ A*q^2 at hQ
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hq₂)]
  have hInv : ‖branchGaugeInv ξ‖ ≤ B*q^2 := by
    calc
      _ ≤ 2*‖infinityUnit‖*‖ξ‖ := norm_branchGaugeInv_le_linear_radius hξ₁
      _ ≤ 2*‖infinityUnit‖*((A+2*a)*q^2) := by gcongr
      _ = _ := by unfold B; ring
  have hF : ‖F‖ ≤ C*A*q^2 := by
    exact hCol.trans ((mul_le_mul_of_nonneg_left hQ hC).trans_eq (by ring))
  have hExp : ‖Complex.exp (kapaevG a z)‖ ≤ Real.exp (-c*q^2) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    have h := kapaevG_contour_descent ha q
    rw [Complex.sub_re,kapaevG_saddle ha,Complex.ofReal_re] at h
    change 2*((kapaevG a z).re - (-(24/5:ℝ)*saddleScale a)) ≤ -(288/5:ℝ)*saddleScale a*q^2 at h
    dsimp [c]
    linarith [saddleScale_pos ha]
  have hD : ‖saddleContourDeriv a q‖ ≤ 180*a*|q| := by
    exact (saddleContourDeriv_bound ha q).trans (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hq₁)])
  have hJ := actual_divided_saddle_additive_jump_recessive ha hx hZero q i j
  change actualDividedSaddleAdditiveJump a x i j q = ((s * Complex.exp (kapaevG a z)) •
    (U * F * branchGaugeInv ξ)) i j at hJ
  rw [norm_mul,hJ]
  calc
    _ ≤ ‖saddleContourDeriv a q‖ * ‖(s * Complex.exp (kapaevG a z)) • (U * F * branchGaugeInv ξ)‖ := by
      gcongr
      exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    _ ≤ (180*a*|q|) * ((S*Real.exp (-c*q^2)) * (4*‖U‖*(C*A*q^2)*(B*q^2))) := by
      rw [norm_smul,norm_mul]
      gcongr
      calc
        _ ≤ 2*‖U*F‖*‖branchGaugeInv ξ‖ := mat2_norm_mul_le _ _
        _ ≤ 2*(2*‖U‖*(C*A*q^2))*(B*q^2) := by
          have hUF : ‖U*F‖ ≤ 2*‖U‖*(C*A*q^2) := (mat2_norm_mul_le _ _).trans (by gcongr)
          gcongr
        _ = _ := by ring
    _ = _ := by
      dsimp [g]
      rw [abs_mul,abs_pow,abs_of_nonneg (Real.exp_pos _).le,←sq_abs]
      ring

/-- In the original spectral variable, subtracting the full oriented saddle
integral yields a holomorphic germ through every nonjunction saddle point. -/
theorem actual_divided_saddle_ambient_subtraction_germ {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) {q : ℝ} (hq : q ≠ 0) (i j : Fin 2) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (saddleContour a q) ∧
      ∀ᶠ z in 𝓝 (saddleContour a q), z ∈ saddleOffContour a →
        actualKapaevDeformedCorrection a ρ x z i j - actualDividedSaddleCauchy a x i j z = E z := by
  have hg := actual_divided_saddle_oriented_jump_integrable h.positiveScale hx hZero i j
  obtain ⟨E,hE,hAgree⟩ := actualDividedSaddle_fullCauchy_subtraction_germ h hx hq i j hg
  obtain ⟨ψ,hψ,hL,hR⟩ := exists_saddleContourHolomorphic_inverse h.positiveScale q
  have hCenter : ψ (saddleContour a q) = (q : ℂ) := by
    have he := hL.eq_of_nhds
    change ψ (saddleContourHolomorphic a (q : ℂ)) = (q : ℂ) at he
    simpa only [saddleContourHolomorphic_real] using he
  have hTo : Tendsto ψ (𝓝 (saddleContour a q)) (𝓝 (q : ℂ)) := by
    simpa only [hCenter] using hψ.continuousAt.tendsto
  refine ⟨E ∘ ψ,hE.comp_of_eq hψ hCenter,?_⟩
  filter_upwards [hTo.eventually hAgree,hR] with z hz hr hOff
  change saddleContourHolomorphic a (ψ z) = z at hr
  have hIm : (ψ z).im ≠ 0 := by
    intro he
    have hReal : ((ψ z).re : ℂ) = ψ z := by
      apply Complex.ext <;> simp [he]
    exact hOff ⟨(ψ z).re, by rw [←saddleContourHolomorphic_real,hReal,hr]⟩
  simpa only [Function.comp_apply,hr] using hz hIm

#print axioms actual_divided_saddle_oriented_jump_integrable
#print axioms actual_divided_saddle_ambient_subtraction_germ

end WP.Analysis.PainleveKapaevSaddleActual
