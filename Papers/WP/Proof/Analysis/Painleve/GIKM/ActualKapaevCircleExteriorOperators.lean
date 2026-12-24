import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorFullL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevExteriorRayCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.BoundedContourKernel
import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded L² operators at the actual exterior rays and matching circle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle MeasureTheory Set Filter PainleveCauchyActual
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private lemma memLp_inverse_one_add_positive : MemLp (fun t : ℝ => (1 + t)⁻¹) 2 rayMeasure := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  apply (integrable_inv_one_add_sq.integrableOn (s := Ioi (0 : ℝ))).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), inv_pow]
  exact inv_anti₀ (by positivity) (by nlinarith only [show 0 < t from ht])

private lemma integrable_rayKernel_of_inverse_sum {K : ℝ → ℂ} (hK : Measurable K)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hBound : ∀ t > 0, ‖K t‖ ≤ A / (b + t)) (f : CauchyHalfRayL2) :
    Integrable (fun t => K t * f t) rayMeasure := by
  let m := min 1 b
  have hm : 0 < m := lt_min (by norm_num) hb
  have hf := ((memLp_inverse_one_add_positive.const_mul (A / m)).integrable_mul ((Lp.memLp f).norm))
  apply hf.mono' (hK.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ht
  have hDen : m * (1 + t) ≤ b + t := by
    rw [mul_add, mul_one]
    have hT := mul_le_mul_of_nonneg_right (min_le_left 1 b) ht₀.le
    rw [one_mul] at hT
    exact add_le_add (min_le_right 1 b) hT
  change ‖K t * f t‖ ≤ (A / m * (1 + t)⁻¹) * ‖f t‖
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ((hBound t ht₀).trans ?_) (norm_nonneg _)
  calc
    _ ≤ A / (m * (1 + t)) := div_le_div_of_nonneg_left hA (by positivity) hDen
    _ = _ := by field_simp [hm.ne', (show 0 < 1 + t by positivity).ne']

set_option maxHeartbeats 500000 in
-- The original normalized Haar measure is used through the literal kernel slices.
private lemma integrable_circleExterior_row {a ε ρ s : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hs : 0 < s) {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Measurable f) (hfInt : Integrable f angularMeasure) :
    Integrable (fun θ => kapaevCircleExteriorKernel a ε ρ s θ * f θ) angularMeasure := by
  have hK : Measurable (fun θ => kapaevCircleExteriorKernel a ε ρ s θ) :=
    measurable_contourKernel_row
      (K := fun p : ℝ × AddCircle (1 : ℝ) => kapaevCircleExteriorKernel a ε ρ p.1 p.2)
      (measurable_kapaevCircleExteriorKernel a ε ρ) s
  have hProd : AEStronglyMeasurable (fun θ => kapaevCircleExteriorKernel a ε ρ s θ * f θ)
      angularMeasure := (hK.mul hf).aestronglyMeasurable
  refine (hfInt.norm.const_mul (2 * ρ / s)).mono' hProd (.of_forall fun θ => ?_)
  change ‖kapaevCircleExteriorKernel a ε ρ s θ * f θ‖ ≤ (2 * ρ / s) * ‖f θ‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_kapaevCircleExteriorKernel_le_radial ha hε hρ hs θ)
    (norm_nonneg _)

private lemma circleDirection_injective : Function.Injective (fourier (T := (1 : ℝ)) 1) := by
  let C := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
  intro θ η h
  apply C.injective
  apply Subtype.ext
  simpa only [C, AddCircle.homeomorphCircle_apply, ← fourier_one] using h

private lemma ae_away_from_exteriorJunction {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∀ᵐ θ ∂angularMeasure, fourier 1 θ ≠ kapaevAiryLeftHalfDirection ε ^ 2 := by
  have h : ∀ᵐ θ ∂angularMeasure, θ ≠ kapaevExteriorJunctionAngle hε := by
    change {θ | θ ≠ kapaevExteriorJunctionAngle hε} ∈ ae angularMeasure
    rw [mem_ae_iff]
    simpa only [compl_ofPred, not_not, ofPred_eq_eq_singleton] using
      kapaev_matching_circle_angular_singleton_null (kapaevExteriorJunctionAngle hε)
  have hJ := (exists_kapaev_airyleft_matching_circle_angular_junction hε).choose_spec.1
  filter_upwards [h] with θ hθ he
  exact hθ (circleDirection_injective (he.trans hJ.symm))

private lemma norm_exteriorCircleKernel_le_angular {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (θ : AddCircle (1 : ℝ)) (s : ℝ) (hs : 0 < s) :
    ‖kapaevExteriorCircleKernel a ε ρ θ s‖ ≤
      2 / (ρ * ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖ + s) := by
  let d := ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖
  have hd : 0 ≤ d := norm_nonneg _
  have h := kapaev_airyleft_matching_circle_junction_distance ha hε hρ.le
    (le_add_of_nonneg_right hs.le : ρ ≤ ρ + s) θ
  rw [add_sub_cancel_left] at h
  change a / 2 * (s + ρ * d) ≤ ‖kapaevAiryScaledLeftRay a ε (ρ + s) -
    kapaevMatchingCircle a (a * ρ) θ‖ at h
  change ‖kapaevExteriorCircleKernel a ε ρ θ s‖ ≤ 2 / (ρ * d + s)
  rw [kapaevExteriorCircleKernel, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ha,
    norm_kapaevAiryLeftRay_tangent hε, mul_one, add_comm (ρ * d) s]
  calc
    _ ≤ a / (a / 2 * (s + ρ * d)) := div_le_div_of_nonneg_left ha.le (by positivity) h
    _ = _ := by field_simp [ha.ne', (by positivity : 0 < s + ρ * d).ne']

set_option maxHeartbeats 500000 in
-- Elaboration identifies the half-ray L² carrier with the actual excess radius measure.
private lemma integrable_exteriorCircle_row {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (f : CauchyHalfRayL2) :
    ∀ᵐ θ ∂angularMeasure, Integrable (fun s => kapaevExteriorCircleKernel a ε ρ θ s * f s)
      rayMeasure := by
  filter_upwards [ae_away_from_exteriorJunction hε] with θ hNear
  let d := ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hNear.symm)
  have hK : Measurable (fun s => kapaevExteriorCircleKernel a ε ρ θ s) :=
    measurable_contourKernel_row
      (K := fun p : AddCircle (1 : ℝ) × ℝ => kapaevExteriorCircleKernel a ε ρ p.1 p.2)
      (measurable_kapaevExteriorCircleKernel a ε ρ) θ
  exact integrable_rayKernel_of_inverse_sum (A := 2) (b := ρ * d) hK (by norm_num)
    (mul_pos hρ hd) (norm_exteriorCircleKernel_le_angular ha hε hρ θ) f

private lemma doubled_square_coefficient (c : ℝ) :
    2 * ENNReal.ofReal c ^ (2 : ℕ) ≤ ENNReal.ofReal (2 * c) ^ (2 : ℕ) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  norm_num
  exact mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _

abbrev circleExteriorBound (ρ : ℝ) := 2 * ((2 * ρ / min 1 (4 * ρ)) * Real.pi)
abbrev exteriorCircleBound (ρ : ℝ) := 2 * ((2 / min 1 (4 * ρ)) * Real.pi)

/-- The whole matching circle gives a bounded Cauchy operator to the original exterior ray. -/
def kapaevCircleExteriorOperator {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1) (hρ : 0 < ρ) :
    CircleCauchyL2 →L[ℂ] CauchyHalfRayL2 := by
  let K := fun p : ℝ × AddCircle (1 : ℝ) => kapaevCircleExteriorKernel a ε ρ p.1 p.2
  have hK : Measurable K := measurable_kapaevCircleExteriorKernel a ε ρ
  refine boundedContourKernelCLM (K := K) (C := circleExteriorBound ρ) (fun f => ?_)
    (fun f => ?_) (by positivity)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact integrable_circleExterior_row ha hε hρ hs (Lp.stronglyMeasurable f).measurable
      ((Lp.memLp f).integrable (by norm_num))
  · have hf : Integrable (f : AddCircle (1 : ℝ) → ℂ) angularMeasure :=
      (Lp.memLp f).integrable (by norm_num)
    have hm := (Lp.stronglyMeasurable f).measurable
    refine contourKernelIntegral_memLp_of_lintegral_square hK hm (Lp.memLp f) ?_
    exact (kapaev_full_circle_to_exterior_lintegral_square ha hε hρ hm hf).trans
      (mul_le_mul_left (doubled_square_coefficient _) _)

/-- The original exterior ray gives a bounded Cauchy operator to the whole matching circle. -/
def kapaevExteriorCircleOperator {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1) (hρ : 0 < ρ) :
    CauchyHalfRayL2 →L[ℂ] CircleCauchyL2 := by
  let K := fun p : AddCircle (1 : ℝ) × ℝ => kapaevExteriorCircleKernel a ε ρ p.1 p.2
  have hK : Measurable K := measurable_kapaevExteriorCircleKernel a ε ρ
  refine boundedContourKernelCLM (K := K) (C := exteriorCircleBound ρ)
    (integrable_exteriorCircle_row ha hε hρ) (fun f => ?_) (by positivity)
  have hm := (Lp.stronglyMeasurable f).measurable
  refine contourKernelIntegral_memLp_of_lintegral_square hK hm (Lp.memLp f) ?_
  exact (kapaev_exterior_to_full_circle_lintegral_square ha hε hρ hm).trans
    (mul_le_mul_left (doubled_square_coefficient _) _)

/-- The circle-to-exterior operator agrees with the original physical integral. -/
theorem kapaevCircleExteriorOperator_ae {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1) (hρ : 0 < ρ)
    (f : CircleCauchyL2) :
    (kapaevCircleExteriorOperator ha hε hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => ∫ θ, kapaevCircleExteriorKernel a ε ρ s θ * f θ ∂angularMeasure := by
  unfold kapaevCircleExteriorOperator
  exact boundedContourKernelCLM_ae _ _ _ f

/-- The exterior-to-circle operator agrees with the original physical integral. -/
theorem kapaevExteriorCircleOperator_ae {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1) (hρ : 0 < ρ)
    (f : CauchyHalfRayL2) :
    (kapaevExteriorCircleOperator ha hε hρ f : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => ∫ s : ℝ in Ioi 0, kapaevExteriorCircleKernel a ε ρ θ s * f s := by
  unfold kapaevExteriorCircleOperator
  exact boundedContourKernelCLM_ae _ _ _ f

/-- Explicit operator bound independent of the original large saddle scale. -/
theorem norm_kapaevCircleExteriorOperator_le {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : ‖kapaevCircleExteriorOperator ha hε hρ‖ ≤ circleExteriorBound ρ := by
  unfold kapaevCircleExteriorOperator
  exact norm_boundedContourKernelCLM_le _ _ _

/-- Explicit reverse operator bound independent of the original large saddle scale. -/
theorem norm_kapaevExteriorCircleOperator_le {a ε ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) : ‖kapaevExteriorCircleOperator ha hε hρ‖ ≤ exteriorCircleBound ρ := by
  unfold kapaevExteriorCircleOperator
  exact norm_boundedContourKernelCLM_le _ _ _

abbrev exteriorRayCrossBound (ε δ : ℝ) :=
  (2 / ‖kapaevAiryLeftHalfDirection ε ^ 2 - kapaevAiryLeftHalfDirection δ ^ 2‖) * Real.pi

/-- The original exterior rays give a bounded cross operator in their actual excess radii. -/
def kapaevExteriorRayCrossOperator {a ε δ ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1)
    (hεδ : ε ≠ δ) (hρ : 0 ≤ ρ) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 := by
  let K := kapaevExteriorRayCrossKernel a ε δ ρ
  have hK : Measurable K := by
    unfold K kapaevExteriorRayCrossKernel kapaevAiryScaledLeftRay
    fun_prop
  refine boundedContourKernelCLM (K := K) (C := exteriorRayCrossBound ε δ)
    (fun f => ?_) (fun f => ?_) (by positivity)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hRow : Measurable (fun t => K (s, t)) := hK.comp (measurable_const.prodMk measurable_id)
    exact integrable_rayKernel_of_inverse_sum hRow (by positivity) hs
      (fun _ ht => norm_kapaevExteriorRayCrossKernel_le ha hε hδ hεδ hρ hs ht) f
  · have hm := (Lp.stronglyMeasurable f).measurable
    exact contourKernelIntegral_memLp_of_lintegral_square hK hm (Lp.memLp f)
      (kapaev_exteriorRay_cross_lintegral_square ha hε hδ hεδ hρ hm)

/-- The cross-ray operator agrees with the original shifted-ray integral. -/
theorem kapaevExteriorRayCrossOperator_ae {a ε δ ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hδ : δ ^ 2 = 1) (hεδ : ε ≠ δ) (hρ : 0 ≤ ρ) (f : CauchyHalfRayL2) :
    (kapaevExteriorRayCrossOperator ha hε hδ hεδ hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => ∫ t : ℝ in Ioi 0, kapaevExteriorRayCrossKernel a ε δ ρ (s, t) * f t := by
  unfold kapaevExteriorRayCrossOperator
  exact boundedContourKernelCLM_ae _ _ _ f

/-- The angle between the actual exterior rays controls the operator norm. -/
theorem norm_kapaevExteriorRayCrossOperator_le {a ε δ ρ : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hδ : δ ^ 2 = 1) (hεδ : ε ≠ δ) (hρ : 0 ≤ ρ) :
    ‖kapaevExteriorRayCrossOperator ha hε hδ hεδ hρ‖ ≤ exteriorRayCrossBound ε δ := by
  unfold kapaevExteriorRayCrossOperator
  exact norm_boundedContourKernelCLM_le _ _ _

end WP.Analysis.PainleveKapaevSaddleActual
