import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevPositiveAiryTailCircleKernels
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorOperators
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Bounded circle cross operators for the positive segment by angular rotation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def positiveJunctionRotation : AddCircle (1 : ℝ) :=
  exists_kapaevPositiveTailCircleKernel_rotation.choose

private def rotateAngularDensity (κ : AddCircle (1 : ℝ)) :
    CircleCauchyL2 →ₗᵢ[ℂ] CircleCauchyL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (κ + ·) (measurePreserving_add_left angularMeasure κ)

private lemma rotateAngularDensity_ae (κ : AddCircle (1 : ℝ)) (f : CircleCauchyL2) :
    (rotateAngularDensity κ f : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => f (κ + θ) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left angularMeasure κ)

/-- The circle-to-positive-line operator in the original angular measure. -/
def kapaevCirclePositiveTailOperator {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    CircleCauchyL2 →L[ℂ] CauchyHalfRayL2 :=
  (kapaevCircleExteriorOperator ha (ε := 1) (by norm_num) hρ).comp
    (rotateAngularDensity (-positiveJunctionRotation)).toContinuousLinearMap

/-- The positive-line-to-circle operator in the original angular measure. -/
def kapaevPositiveTailCircleOperator {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    CauchyHalfRayL2 →L[ℂ] CircleCauchyL2 :=
  (rotateAngularDensity positiveJunctionRotation).toContinuousLinearMap.comp
    (kapaevExteriorCircleOperator ha (ε := 1) (by norm_num) hρ)

theorem norm_kapaevCirclePositiveTailOperator_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ‖kapaevCirclePositiveTailOperator ha hρ‖ ≤ circleExteriorBound ρ := by
  have hB := norm_kapaevCircleExteriorOperator_le ha (ε := 1) (by norm_num) hρ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  change ‖kapaevCircleExteriorOperator ha (ε := 1) (by norm_num) hρ
    (rotateAngularDensity (-positiveJunctionRotation) f)‖ ≤ _
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa only [LinearIsometry.norm_map] using mul_le_mul_of_nonneg_right hB (norm_nonneg f))

theorem norm_kapaevPositiveTailCircleOperator_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ‖kapaevPositiveTailCircleOperator ha hρ‖ ≤ exteriorCircleBound ρ := by
  have hB := norm_kapaevExteriorCircleOperator_le ha (ε := 1) (by norm_num) hρ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  change ‖rotateAngularDensity positiveJunctionRotation
    (kapaevExteriorCircleOperator ha (ε := 1) (by norm_num) hρ f)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

theorem kapaevCirclePositiveTailOperator_ae {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : CircleCauchyL2) :
    (kapaevCirclePositiveTailOperator ha hρ f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s => ∫ θ, kapaevCirclePositiveTailKernel a ρ s θ * f θ ∂angularMeasure := by
  let κ := positiveJunctionRotation
  let fR := rotateAngularDensity (-κ) f
  have hR := kapaevCircleExteriorOperator_ae ha (ε := 1) (by norm_num) hρ fR
  have hM : MeasurePreserving (MeasurableEquiv.addLeft κ) angularMeasure angularMeasure :=
    measurePreserving_add_left angularMeasure κ
  have hF := hM.quasiMeasurePreserving.ae_eq_comp (rotateAngularDensity_ae (-κ) f)
  filter_upwards [hR] with s hs
  change kapaevCircleExteriorOperator ha (ε := 1) (by norm_num) hρ fR s = _
  rw [hs]
  rw [← hM.integral_comp' (fun θ => kapaevCircleExteriorKernel a 1 ρ s θ * fR θ)]
  apply integral_congr_ae
  filter_upwards [hF] with θ hθ
  change fR (κ + θ) = f (-κ + (κ + θ)) at hθ
  change kapaevCircleExteriorKernel a 1 ρ s (κ + θ) * fR (κ + θ) = _
  rw [hθ, neg_add_cancel_left]
  exact congrArg (· * f θ) (exists_kapaevPositiveTailCircleKernel_rotation.choose_spec a ρ s θ).1.symm

theorem kapaevPositiveTailCircleOperator_ae {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : CauchyHalfRayL2) :
    (kapaevPositiveTailCircleOperator ha hρ f : AddCircle (1 : ℝ) → ℂ) =ᵐ[angularMeasure]
      fun θ => ∫ s in Ioi (0 : ℝ), kapaevPositiveTailCircleKernel a ρ θ s * f s := by
  let κ := positiveJunctionRotation
  let g := kapaevExteriorCircleOperator ha (ε := 1) (by norm_num) hρ f
  have hG := kapaevExteriorCircleOperator_ae ha (ε := 1) (by norm_num) hρ f
  have hM := measurePreserving_add_left angularMeasure κ
  filter_upwards [rotateAngularDensity_ae κ g, hM.quasiMeasurePreserving.ae_eq_comp hG]
    with θ hθ hK
  change rotateAngularDensity κ g θ = _
  rw [hθ]
  change g (κ + θ) = _ at hK
  rw [hK]
  apply integral_congr_ae
  exact .of_forall fun s => congrArg (· * f s)
    (exists_kapaevPositiveTailCircleKernel_rotation.choose_spec a ρ s θ).2.symm

end WP.Analysis.PainleveKapaevSaddleActual
