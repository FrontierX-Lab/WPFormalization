import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleSaddleCrossKernels
import Mathlib.MeasureTheory.Function.L2Space

/-! The original matching-circle and saddle cross integrals in L². -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory PainleveCauchyActual
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev saddleLineL2 := Lp ℂ 2 (volume : Measure ℝ)

lemma memLp_inverse_add_abs : MemLp (fun q : ℝ => (1 + |q|)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  apply integrable_inv_one_add_sq.mono' (by fun_prop)
  exact .of_forall fun q => by
    have h₀ : 0 < 1 + q ^ 2 := by positivity
    have h : 1 + q ^ 2 ≤ (1 + |q|) ^ 2 := by nlinarith only [sq_abs q, abs_nonneg q]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow]
    exact inv_anti₀ h₀ h

lemma memLp_inverse_add_sq : MemLp (fun q : ℝ => (1 + q ^ 2)⁻¹) 2 volume := by
  apply (memLp_inverse_add_abs.const_mul (2 : ℝ)).mono' (by fun_prop)
  exact .of_forall fun q => by
    have h₀ : 0 < 1 + |q| := by positivity
    have h₁ : 0 < 1 + q ^ 2 := by positivity
    have hSq := sq_nonneg (|q| - 1 / 4)
    have hDen : (1 + |q|) / 2 ≤ 1 + q ^ 2 := by nlinarith only [hSq, sq_abs q]
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h₁.le)]
    calc
      _ ≤ ((1 + |q|) / 2)⁻¹ := inv_anti₀ (by positivity) hDen
      _ = _ := by rw [inv_div, div_eq_mul_inv]

private lemma continuous_kapaevMatchingCircle (a R : ℝ) :
    Continuous (kapaevMatchingCircle a R) := by
  unfold kapaevMatchingCircle circleCauchyPoint
  exact continuous_const.add ((map_continuous (fourier (T := (1 : ℝ)) 1)).const_mul (R : ℂ))

/-- The normalized angular Cauchy integral maps the circle density to the original saddle L². -/
theorem kapaevMatchingCircle_to_saddle_integral_memLp {a R : ℝ} (ha : 0 < a)
    (hR₀ : 0 ≤ R) (hR : R ≤ a) (f : CircleCauchyL2) :
    let g := fun q => ∫ θ : AddCircle (1 : ℝ),
      ((R : ℂ) * fourier 1 θ) / (kapaevMatchingCircle a R θ - saddleContour a q) * f θ
      ∂angularMeasure
    MemLp g 2 volume := by
  let F := fun p : ℝ × AddCircle (1 : ℝ) =>
    ((R : ℂ) * fourier 1 p.2) / (kapaevMatchingCircle a R p.2 - saddleContour a p.1) * f p.2
  let g := fun q => ∫ θ : AddCircle (1 : ℝ), F (q, θ) ∂angularMeasure
  let A := ∫ θ : AddCircle (1 : ℝ), ‖f θ‖ ∂angularMeasure
  have hf : Integrable (f : AddCircle (1 : ℝ) → ℂ) angularMeasure :=
    (Lp.memLp f).integrable (by norm_num)
  have hF : Measurable F := by
    have hC := (continuous_kapaevMatchingCircle a R).measurable
    have hS := (saddleContour_continuous a).measurable
    have hfM := (Lp.stronglyMeasurable f).measurable
    have hDir := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
    unfold F
    fun_prop
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hBound (q : ℝ) : ‖g q‖ ≤ (2 * A) * (1 + q ^ 2)⁻¹ := by
    have h := norm_integral_le_of_norm_le (hf.norm.const_mul (2 / (1 + q ^ 2)))
      (.of_forall fun θ => by
        change ‖F (q, θ)‖ ≤ (2 / (1 + q ^ 2)) * ‖f θ‖
        unfold F
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (norm_kapaevMatchingCircle_to_saddle_kernel_le ha hR₀ hR θ q) (norm_nonneg _))
    change ‖g q‖ ≤ ∫ θ, (2 / (1 + q ^ 2)) * ‖f θ‖ ∂angularMeasure at h
    rw [integral_const_mul] at h
    exact h.trans_eq (by dsimp only [A]; ring)
  exact (memLp_inverse_add_sq.const_mul (2 * A)).mono' hg.aestronglyMeasurable (.of_forall hBound)

/-- The literal saddle-to-circle integral maps the original saddle density to angular L². -/
theorem saddle_to_kapaevMatchingCircle_integral_memLp {a R : ℝ} (ha : 0 < a)
    (hR₀ : 0 ≤ R) (hR : R ≤ a) (f : saddleLineL2) :
    let g := fun θ => ∫ q : ℝ,
      saddleContourDeriv a q / (saddleContour a q - kapaevMatchingCircle a R θ) * f q
    MemLp g 2 angularMeasure := by
  let F := fun p : AddCircle (1 : ℝ) × ℝ =>
    saddleContourDeriv a p.2 / (saddleContour a p.2 - kapaevMatchingCircle a R p.1) * f p.2
  let g := fun θ => ∫ q : ℝ, F (θ, q)
  let B := ∫ q : ℝ, (360 * (1 + |q|)⁻¹) * ‖f q‖
  have hF : Measurable F := by
    have hC := (continuous_kapaevMatchingCircle a R).measurable
    have hS := (saddleContour_continuous a).measurable
    have hD := (saddleContourDeriv_continuous a).measurable
    have hfM := (Lp.stronglyMeasurable f).measurable
    unfold F
    fun_prop
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hInt : Integrable (fun q : ℝ => (360 * (1 + |q|)⁻¹) * ‖f q‖) volume :=
    ((memLp_inverse_add_abs.const_mul 360).integrable_mul ((Lp.memLp f).norm))
  have hBound (θ : AddCircle (1 : ℝ)) : ‖g θ‖ ≤ B := by
    apply norm_integral_le_of_norm_le hInt
    exact .of_forall fun q => by
      change ‖F (θ, q)‖ ≤ (360 * (1 + |q|)⁻¹) * ‖f q‖
      unfold F
      rw [norm_mul, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (norm_saddle_to_kapaevMatchingCircle_kernel_le ha hR₀ hR θ q)
        (norm_nonneg _)
  exact MemLp.of_bound hg.aestronglyMeasurable B (.of_forall hBound)

end WP.Analysis.PainleveKapaevSaddleActual
