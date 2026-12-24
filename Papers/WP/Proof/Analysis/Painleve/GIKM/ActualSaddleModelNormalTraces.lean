import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleModelJumpDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalTraces
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleCauchyAnalytic

/-! The literal original model has both global normal Cauchy traces. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Matrix Set PainleveCauchyActual PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

private lemma saddleJumpExponential_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (saddleJumpExponential a) volume := by
  have hMeas := (saddleJumpExponential_memLp ha).aestronglyMeasurable
  let c : ℝ := (288 / 5) * saddleScale a
  have hc : 0 < c := by dsimp [c]; positivity [saddleScale_pos ha]
  apply ((integrable_exp_neg_mul_sq hc).const_mul
    (Real.exp (-(48 / 5 : ℝ) * saddleScale a))).mono' hMeas
  exact .of_forall fun q => by
    simpa only [c, neg_mul] using norm_saddleJumpExponential_le ha q

private lemma saddleModelJumpDensity_integrable {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    Integrable (saddleModelJumpDensity ha σ i j : ℝ → ℂ) volume :=
  ((saddleJumpExponential_integrable ha).const_mul (σ / 2 * saddleModelMatrix a i j)).congr
    (saddleModelJumpDensity_ae ha σ i j).symm

/-- The literal point reached by the original normal displacement. -/
def saddleNormalPoint (a x ε : ℝ) : ℂ :=
  saddleContour a x + (ε : ℂ) * I * saddleContourDeriv a x

/-- Small nonzero points on the actual normals lie in the analytic complement. -/
theorem saddleNormalPoint_mem_offContour {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (x : ℝ) : saddleNormalPoint a x ε ∈ saddleOffContour a := by
  rintro ⟨s, hs⟩
  exact saddleContour_ne_normalDisplacement ha hε hSmall x s hs

/-- The same explicit model is holomorphic at every such actual normal point. -/
theorem actualSaddleModel_analyticAt_normalPoint {a ε : ℝ} (ha : 0 < a) (hε : ε ≠ 0)
    (hSmall : |ε| ≤ 1 / 2000000) (σ : ℂ) (x : ℝ) :
    AnalyticAt ℂ (actualSaddleModel a σ) (saddleNormalPoint a x ε) :=
  actualSaddleModel_analytic ha σ _ (saddleNormalPoint_mem_offContour ha hε hSmall x)

private lemma saddleModel_entry_eq_literal_integral (a : ℝ)
    (σ : ℂ) (i j : Fin 2) (x ε : ℝ) :
    actualSaddleModel a σ (saddleNormalPoint a x ε) i j - (1 : Mat2) i j =
      ∫ q : ℝ, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε q *
        ((σ / 2 * saddleModelMatrix a i j) * saddleJumpExponential a q) := by
  let z := saddleNormalPoint a x ε
  let k : ℂ := σ / ((4 : ℂ) * (Real.pi : ℂ) * I)
  let m := saddleModelMatrix a i j
  change (1 : Mat2) i j + (k * actualSaddleCauchy a z) * m - (1 : Mat2) i j = _
  rw [add_sub_cancel_left, mul_right_comm k]
  unfold actualSaddleCauchy
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun q => by
    have he : saddleContour a q - z =
        saddleContour a q - saddleContour a x - (ε : ℂ) * I * saddleContourDeriv a x := by
      unfold z saddleNormalPoint
      ring
    dsimp only [k, m]
    rw [actualSaddleIntegrand, (saddleContour_hasDerivAt a q).deriv, he]
    unfold saddleJumpExponential curvedDisplacedKernel
    have hc : (4 : ℂ) * (Real.pi : ℂ) * I = 2 * cauchyFactor := by unfold cauchyFactor; ring
    rw [hc]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private lemma saddleModel_entry_eq_literal_integral_ae {a : ℝ} (ha : 0 < a)
    (σ : ℂ) (i j : Fin 2) (x ε : ℝ) :
    actualSaddleModel a σ (saddleNormalPoint a x ε) i j - (1 : Mat2) i j =
      ∫ q : ℝ, curvedDisplacedKernel (saddleContour a) (saddleContourDeriv a) x ε q *
        saddleModelJumpDensity ha σ i j q := by
  rw [saddleModel_entry_eq_literal_integral a σ i j x ε]
  apply integral_congr_ae
  exact (saddleModelJumpDensity_ae ha σ i j).symm.mono fun q hq => congrArg (_ * ·) hq

/-- The upper displaced entries are the actual normalized saddle model minus identity. -/
theorem actualSaddleModel_upper_normal_ae {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) {y : ℝ}
    (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (upperSaddleCauchyAtHeight ha (saddleModelJumpDensity ha σ i j) y : ℝ → ℂ) =ᵐ[volume]
      fun x => actualSaddleModel a σ (saddleNormalPoint a x y) i j - (1 : Mat2) i j := by
  filter_upwards [upperSaddleCauchyAtHeight_ae_of_integrable ha (saddleModelJumpDensity ha σ i j)
    (saddleModelJumpDensity_integrable ha σ i j) hy hSmall] with x hx
  exact hx.trans (saddleModel_entry_eq_literal_integral_ae ha σ i j x y).symm

/-- The lower displaced entries are the actual normalized saddle model minus identity. -/
theorem actualSaddleModel_lower_normal_ae {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) {y : ℝ}
    (hy : 0 < y) (hSmall : y ≤ 1 / 2000000) :
    (lowerSaddleCauchyAtDepth ha (saddleModelJumpDensity ha σ i j) y : ℝ → ℂ) =ᵐ[volume]
      fun x => actualSaddleModel a σ (saddleNormalPoint a x (-y)) i j - (1 : Mat2) i j := by
  filter_upwards [lowerSaddleCauchyAtDepth_ae_of_integrable ha (saddleModelJumpDensity ha σ i j)
    (saddleModelJumpDensity_integrable ha σ i j) hy hSmall] with x hx
  exact hx.trans (saddleModel_entry_eq_literal_integral_ae ha σ i j x (-y)).symm

/-- The literal model's two global strong L² normal limits have the original jump density. -/
theorem actualSaddleModel_bilateral_normal_limits {a : ℝ} (ha : 0 < a) (σ : ℂ) (i j : Fin 2) :
    let w := saddleModelJumpDensity ha σ i j
    Tendsto (upperSaddleCauchyAtHeight ha w) (𝓝[>] (0 : ℝ)) (𝓝 (upperSaddleCauchyBoundary ha w)) ∧
    Tendsto (lowerSaddleCauchyAtDepth ha w) (𝓝[>] (0 : ℝ)) (𝓝 (lowerSaddleCauchyBoundary ha w)) ∧
      upperSaddleCauchyBoundary ha w - lowerSaddleCauchyBoundary ha w = w :=
  ⟨tendsto_upperSaddleCauchyAtHeight ha _, tendsto_lowerSaddleCauchyAtDepth ha _,
    upper_sub_lowerSaddleCauchyBoundary ha _⟩

end WP.Analysis.PainleveKapaevSaddleActual
