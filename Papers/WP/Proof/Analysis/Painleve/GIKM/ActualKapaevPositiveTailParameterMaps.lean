import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.RestrictedLineOperators
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! The positive segment's endpoint reversal and the two halves of the original saddle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open MeasureTheory Set Filter PainleveCauchyActual
open scoped ENNReal

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
private abbrev SaddleL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private lemma positiveTail_subset_ray (ρ : ℝ) : Ioo (0 : ℝ) (3 - ρ) ⊆ Ioi 0 :=
  fun _ hs => hs.1

/-- Restrict the real half-ray to the original finite segment parameter. -/
def restrictPositiveTail (ρ : ℝ) : CauchyHalfRayL2 →L[ℂ] KapaevPositiveAiryTailL2 ρ :=
  restrictNestedLine (positiveTail_subset_ray ρ)

/-- Use the segment on the half-ray with zero density past its endpoint. -/
def extendPositiveTail (ρ : ℝ) : KapaevPositiveAiryTailL2 ρ →L[ℂ] CauchyHalfRayL2 :=
  extendNestedLine measurableSet_Ioo (positiveTail_subset_ray ρ)

theorem restrictPositiveTail_ae (ρ : ℝ) (f : CauchyHalfRayL2) :
    (restrictPositiveTail ρ f : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ] f :=
  restrictNestedLine_ae _ f

theorem extendPositiveTail_ae (ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) :
    (extendPositiveTail ρ f : ℝ → ℂ) =ᵐ[rayMeasure] (Ioo 0 (3 - ρ)).indicator f :=
  extendNestedLine_ae _ _ f

theorem norm_restrictPositiveTail_le (ρ : ℝ) : ‖restrictPositiveTail ρ‖ ≤ 1 :=
  norm_restrictNestedLine_le _

theorem norm_extendPositiveTail_le (ρ : ℝ) : ‖extendPositiveTail ρ‖ ≤ 1 :=
  norm_extendNestedLine_le _ _

/-- The change to distance from the positive segment's saddle endpoint. -/
def positiveTailEndpointReflection (ρ : ℝ) : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (3 - ρ))

theorem positiveTailEndpointReflection_apply (ρ t : ℝ) :
    positiveTailEndpointReflection ρ t = 3 - ρ - t := by
  change (3 - ρ) + -t = _
  rfl

theorem measurePreserving_positiveTailEndpointReflection (ρ : ℝ) :
    MeasurePreserving (positiveTailEndpointReflection ρ) (kapaevPositiveAiryTailMeasure ρ)
      (kapaevPositiveAiryTailMeasure ρ) := by
  have h := ((measurePreserving_add_left volume (3 - ρ)).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))).restrict_preimage
      (s := Ioo (0 : ℝ) (3 - ρ)) measurableSet_Ioo
  have hS : (positiveTailEndpointReflection ρ) ⁻¹' Ioo (0 : ℝ) (3 - ρ) =
      Ioo (0 : ℝ) (3 - ρ) := by
    ext x
    simp only [mem_preimage, positiveTailEndpointReflection_apply, mem_Ioo]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  change MeasurePreserving (positiveTailEndpointReflection ρ)
    (volume.restrict ((positiveTailEndpointReflection ρ) ⁻¹' Ioo 0 (3 - ρ)))
    (kapaevPositiveAiryTailMeasure ρ) at h
  rw [hS] at h
  exact h

/-- The exact half-line source parameter at the saddle endpoint of the positive segment. -/
def reversePositiveTail (ρ : ℝ) : KapaevPositiveAiryTailL2 ρ →ₗᵢ[ℂ] KapaevPositiveAiryTailL2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_positiveTailEndpointReflection ρ)

theorem reversePositiveTail_ae (ρ : ℝ) (f : KapaevPositiveAiryTailL2 ρ) :
    (reversePositiveTail ρ f : ℝ → ℂ) =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun t => f (3 - ρ - t) :=
  (Lp.coeFn_compMeasurePreserving f (measurePreserving_positiveTailEndpointReflection ρ)).mono
    fun t ht => ht.trans (congrArg f (positiveTailEndpointReflection_apply ρ t))

private lemma identity_saddle_to_univ :
    MeasurePreserving (@id ℝ) (volume.restrict univ) (volume : Measure ℝ) := by
  rw [Measure.restrict_univ]
  exact MeasurePreserving.id volume

private lemma identity_univ_to_saddle :
    MeasurePreserving (@id ℝ) volume ((volume : Measure ℝ).restrict univ) := by
  rw [Measure.restrict_univ]
  exact MeasurePreserving.id volume

/-- Restrict to the positive half of the original real saddle parameter. -/
def restrictSaddlePositive : SaddleL2 →L[ℂ] CauchyHalfRayL2 :=
  (restrictNestedLine (subset_univ (Ioi (0 : ℝ)))).comp
    (Lp.compMeasurePreservingₗᵢ ℂ id identity_saddle_to_univ).toContinuousLinearMap

/-- Extend a function on the positive saddle half by zero to the full original saddle. -/
def extendSaddlePositive : CauchyHalfRayL2 →L[ℂ] SaddleL2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ id identity_univ_to_saddle).toContinuousLinearMap.comp
    (extendNestedLine measurableSet_Ioi (subset_univ (Ioi (0 : ℝ))))

theorem restrictSaddlePositive_ae (f : SaddleL2) :
    (restrictSaddlePositive f : ℝ → ℂ) =ᵐ[rayMeasure] f := by
  let g := (Lp.compMeasurePreservingₗᵢ ℂ id identity_saddle_to_univ) f
  change (restrictNestedLine (subset_univ (Ioi (0 : ℝ))) g : ℝ → ℂ) =ᵐ[rayMeasure] f
  exact (restrictNestedLine_ae (subset_univ (Ioi (0 : ℝ))) g).trans
    (ae_mono (Measure.restrict_mono (subset_univ _) le_rfl)
      (Lp.coeFn_compMeasurePreserving f identity_saddle_to_univ))

theorem extendSaddlePositive_ae (f : CauchyHalfRayL2) :
    (extendSaddlePositive f : ℝ → ℂ) =ᵐ[volume] (Ioi 0).indicator f := by
  let g := extendNestedLine measurableSet_Ioi (subset_univ (Ioi (0 : ℝ))) f
  exact (Lp.coeFn_compMeasurePreserving g identity_univ_to_saddle).trans
    (by
      change (g : ℝ → ℂ) =ᵐ[volume] (Ioi 0).indicator f
      simpa only [Measure.restrict_univ] using
        (extendNestedLine_ae measurableSet_Ioi (subset_univ (Ioi (0 : ℝ))) f))

theorem norm_restrictSaddlePositive_le : ‖restrictSaddlePositive‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  let g := Lp.compMeasurePreservingₗᵢ ℂ id identity_saddle_to_univ f
  change ‖restrictNestedLine (subset_univ (Ioi (0 : ℝ))) g‖ ≤ 1 * ‖f‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right (norm_restrictNestedLine_le _) (norm_nonneg _))

theorem norm_extendSaddlePositive_le : ‖extendSaddlePositive‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖(Lp.compMeasurePreservingₗᵢ ℂ id identity_univ_to_saddle)
    (extendNestedLine measurableSet_Ioi (subset_univ (Ioi (0 : ℝ))) f)‖ ≤ 1 * ‖f‖
  rw [LinearIsometry.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_extendNestedLine_le _ _) (norm_nonneg _))

/-- Read the original saddle at the reflected real parameter. -/
def reverseSaddle : SaddleL2 →ₗᵢ[ℂ] SaddleL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem reverseSaddle_ae (f : SaddleL2) : (reverseSaddle f : ℝ → ℂ) =ᵐ[volume] fun q => f (-q) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg (volume : Measure ℝ))

end WP.Analysis.PainleveKapaevSaddleActual
