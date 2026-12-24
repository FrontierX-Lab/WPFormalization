import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleAiryCrossKernels
import Papers.WP.Proof.Analysis.Painleve.GIKM.GlobalCauchyRemainderSchur

/-! Bounded literal cross-contour integrals with the original exponential jumps. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set MeasureTheory PainleveCauchyActual
open scoped ENNReal

private lemma half_radius_le_quadratic (q r : ℝ) (hr : 0 ≤ r) :
    (1 + |q| + r) / 2 ≤ 1 + q ^ 2 + r := by
  nlinarith only [sq_nonneg (|q| - 1 / 4), sq_abs q, hr]

/-- The cross kernel including the original exterior jump, extended by zero below the tail. -/
def exteriorToSaddleWeighted (a ε ρ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Prod.snd ⁻¹' Ici ρ).indicator (fun b : ℝ × ℝ =>
    ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
      (kapaevAiryScaledLeftRay a ε b.2 - saddleContour a b.1) *
        Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε b.2))) p

lemma exteriorToSaddleWeighted_measurable (a ε ρ : ℝ) :
    Measurable (exteriorToSaddleWeighted a ε ρ) := by
  unfold exteriorToSaddleWeighted
  apply Measurable.indicator _ (measurable_snd measurableSet_Ici)
  have hS := (saddleContour_continuous a).measurable
  unfold kapaevAiryScaledLeftRay kapaevG
  fun_prop

lemma norm_exteriorToSaddleWeighted_le {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) (q r : ℝ) :
    ‖exteriorToSaddleWeighted a ε ρ (q, r)‖ ≤ 4 * Real.exp (-8 * a) / (1 + |q| + |r|) := by
  by_cases hr : ρ ≤ r
  · have hr₀ : 0 ≤ r := hρ.le.trans hr
    rw [exteriorToSaddleWeighted,
      indicator_of_mem (show (q, r) ∈ Prod.snd ⁻¹' Ici ρ from hr), norm_mul, abs_of_nonneg hr₀]
    have hRad : 1 ≤ Real.sqrt (a * r) := Real.one_le_sqrt.mpr
      (hTail.trans (mul_le_mul_of_nonneg_left hr ha.le))
    have hExp : ‖Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε r))‖ ≤
        Real.exp (-8 * a) := by
      rw [kapaevAiryScaledLeftRay_eq ha hr₀]
      refine (norm_kapaevAiryLeftRay_exponential_le ha.le hε hRad).trans ?_
      refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
      nlinarith only [sq_nonneg (Real.sqrt (a * r))]
    have hKer : (2 : ℝ) / (1 + q ^ 2 + r) ≤ 4 / (1 + |q| + r) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [half_radius_le_quadratic q r hr₀]
    refine (mul_le_mul ((norm_kapaevAiryLeftRay_to_saddle_kernel_le ha hε hr₀ q).trans hKer)
      hExp (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [exteriorToSaddleWeighted,
      indicator_of_notMem (show (q, r) ∉ Prod.snd ⁻¹' Ici ρ from hr), norm_zero]
    positivity

/-- The original exterior-to-saddle jump kernel has an exponentially small L² operator bound. -/
theorem exteriorToSaddleWeighted_memLp {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) {f : ℝ → ℂ}
    (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    let g := fun q => ∫ r : ℝ, exteriorToSaddleWeighted a ε ρ (q, r) * f r
    (∀ᵐ q ∂volume, Integrable (fun r => exteriorToSaddleWeighted a ε ρ (q, r) * f r) volume) ∧
      MemLp g 2 volume ∧
      eLpNorm g 2 volume ≤
        ENNReal.ofReal (8 * Real.exp (-8 * a) * Real.pi) * eLpNorm f 2 volume := by
  have h := inverse_combined_radius_kernel_memLp (exteriorToSaddleWeighted_measurable a ε ρ)
    hf hf₂ (by positivity) (norm_exteriorToSaddleWeighted_le ha hε hρ hTail)
  simpa only [show (2 * (4 * Real.exp (-8 * a)) * Real.pi : ℝ) =
    8 * Real.exp (-8 * a) * Real.pi by ring] using h

/-- The reverse cross kernel includes the original saddle jump weight.
The dimensionless exterior variable is extended evenly across its endpoint. -/
def saddleToExteriorWeighted (a ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  saddleContourDeriv a p.2 / (saddleContour a p.2 - kapaevAiryScaledLeftRay a ε |p.1|) *
    saddleJumpExponential a p.2

lemma saddleToExteriorWeighted_measurable (a ε : ℝ) :
    Measurable (saddleToExteriorWeighted a ε) := by
  have hS := (saddleContour_continuous a).measurable
  have hD := (saddleContourDeriv_continuous a).measurable
  unfold saddleToExteriorWeighted kapaevAiryScaledLeftRay saddleJumpExponential kapaevG
  fun_prop

private lemma norm_weighted_saddleJumpExponential_le {a : ℝ} (ha : 1 ≤ a) (q : ℝ) :
    (1 + |q|) * ‖saddleJumpExponential a q‖ ≤ 2 * Real.exp (-(48 / 5 : ℝ) * saddleScale a) := by
  have ha₀ : 0 < a := by linarith
  let b : ℝ := (288 / 5) * saddleScale a
  let E := Real.exp (-(48 / 5 : ℝ) * saddleScale a)
  have hs : 1 ≤ saddleScale a := by
    rw [← saddleWidth_sq ha₀]
    exact one_le_pow₀ (ha.trans (saddleWidth_ge ha))
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hbq : 0 ≤ b * q ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hExp : (1 + |q|) * Real.exp (-(b * q ^ 2)) ≤ 2 := by
    by_cases hq : |q| ≤ 1
    · calc
        _ ≤ (1 + |q|) * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hbq)) (by positivity)
        _ ≤ 2 := by linarith
    · have hq₁ : 1 ≤ |q| := (lt_of_not_ge hq).le
      have hSq : |q| ≤ q ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hq₁ (abs_nonneg q)
        simpa only [one_mul, ← pow_two, sq_abs] using h
      have hRate : q ^ 2 ≤ b * q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hb
      have hPow : 1 + |q| ≤ Real.exp (b * q ^ 2) :=
        (by linarith only [hSq, hRate] : 1 + |q| ≤ b * q ^ 2 + 1).trans (Real.add_one_le_exp _)
      rw [Real.exp_neg]
      calc
        _ ≤ Real.exp (b * q ^ 2) * (Real.exp (b * q ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hPow (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        _ ≤ 2 := by norm_num
  have h := norm_saddleJumpExponential_le ha₀ q
  have hV : ‖saddleJumpExponential a q‖ ≤ E * Real.exp (-(b * q ^ 2)) := by
    simpa only [b, E, neg_mul] using h
  calc
    _ ≤ (1 + |q|) * (E * Real.exp (-(b * q ^ 2))) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = ((1 + |q|) * Real.exp (-(b * q ^ 2))) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le

lemma norm_saddleToExteriorWeighted_le {a ε : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (r q : ℝ) : ‖saddleToExteriorWeighted a ε (r, q)‖ ≤
      720 * Real.exp (-(48 / 5 : ℝ) * saddleScale a) / (1 + |r| + |q|) := by
  have ha₀ : 0 < a := by linarith
  let E := Real.exp (-(48 / 5 : ℝ) * saddleScale a)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let d := 1 + q ^ 2 + |r|
  have hd : 0 < d := by dsimp [d]; positivity
  rw [saddleToExteriorWeighted, norm_mul]
  calc
    _ ≤ (180 * (1 + |q|) / d) * ‖saddleJumpExponential a q‖ :=
      mul_le_mul_of_nonneg_right
        (norm_saddle_to_kapaevAiryLeftRay_kernel_le ha₀ hε (abs_nonneg r) q)
        (norm_nonneg _)
    _ = (180 / d) * ((1 + |q|) * ‖saddleJumpExponential a q‖) := by ring
    _ ≤ (180 / d) * (2 * E) := mul_le_mul_of_nonneg_left
      (norm_weighted_saddleJumpExponential_le ha q) (by positivity)
    _ = (360 * E) / d := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hd (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left (half_radius_le_quadratic q |r| (abs_nonneg r)) hE
      dsimp [d, E] at h ⊢
      nlinarith only [h]

/-- The reverse weighted cross-contour operator is also exponentially small on L². -/
theorem saddleToExteriorWeighted_memLp {a ε : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    {f : ℝ → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    let g := fun r => ∫ q : ℝ, saddleToExteriorWeighted a ε (r, q) * f q
    (∀ᵐ r ∂volume, Integrable (fun q => saddleToExteriorWeighted a ε (r, q) * f q) volume) ∧
      MemLp g 2 volume ∧ eLpNorm g 2 volume ≤
        ENNReal.ofReal (1440 * Real.exp (-(48 / 5 : ℝ) * saddleScale a) * Real.pi) *
          eLpNorm f 2 volume := by
  have h := inverse_combined_radius_kernel_memLp (saddleToExteriorWeighted_measurable a ε)
    hf hf₂ (by positivity) (norm_saddleToExteriorWeighted_le ha hε)
  simpa only [show (2 * (720 * Real.exp (-(48 / 5 : ℝ) * saddleScale a)) * Real.pi : ℝ) =
    1440 * Real.exp (-(48 / 5 : ℝ) * saddleScale a) * Real.pi by ring] using h

end WP.Analysis.PainleveKapaevSaddleActual
