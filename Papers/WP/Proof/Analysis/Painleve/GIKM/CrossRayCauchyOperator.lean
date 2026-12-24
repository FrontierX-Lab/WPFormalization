import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedCauchySchur
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The exact bounded Cauchy operator between two distinct rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

abbrev CauchyHalfRayL2 : Type := Lp ℂ 2 rayMeasure

private def crossRayIntegral (v w : ℂ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t, ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t ∂rayMeasure

private lemma crossRayIntegral_memLp {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f : CauchyHalfRayL2) : MemLp (crossRayIntegral v w f) 2 rayMeasure :=
  (cross_ray_cauchy_memLp hv hw hvw (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2.1

private def crossRayL2 {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  (crossRayIntegral_memLp hv hw hvw f).toLp _

private lemma crossRayL2_ae {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f : CauchyHalfRayL2) :
    (crossRayL2 hv hw hvw f : ℝ → ℂ) =ᵐ[rayMeasure] crossRayIntegral v w f :=
  (crossRayIntegral_memLp hv hw hvw f).coeFn_toLp

private lemma crossRayL2_add {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f g : CauchyHalfRayL2) :
    crossRayL2 hv hw hvw (f + g) = crossRayL2 hv hw hvw f + crossRayL2 hv hw hvw g := by
  apply Lp.ext
  have hf := (cross_ray_cauchy_memLp hv hw hvw (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1
  have hg := (cross_ray_cauchy_memLp hv hw hvw (Lp.stronglyMeasurable g).measurable (Lp.memLp g)).1
  filter_upwards [crossRayL2_ae hv hw hvw (f + g), crossRayL2_ae hv hw hvw f,
    crossRayL2_ae hv hw hvw g, Lp.coeFn_add (crossRayL2 hv hw hvw f) (crossRayL2 hv hw hvw g),
    hf, hg] with s hfg hfs hgs hsum hfint hgint
  rw [hfg, hsum, Pi.add_apply, hfs, hgs]
  unfold crossRayIntegral
  rw [← integral_add hfint hgint]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with t ht
  rw [ht, Pi.add_apply, mul_add]

private lemma crossRayL2_smul {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (c : ℂ) (f : CauchyHalfRayL2) :
    crossRayL2 hv hw hvw (c • f) = c • crossRayL2 hv hw hvw f := by
  apply Lp.ext
  filter_upwards [crossRayL2_ae hv hw hvw (c • f), crossRayL2_ae hv hw hvw f,
    Lp.coeFn_smul c (crossRayL2 hv hw hvw f)] with s hs hs' hsmul
  rw [hs, hsmul, Pi.smul_apply, hs', smul_eq_mul]
  unfold crossRayIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_crossRayL2_le {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f : CauchyHalfRayL2) :
    ‖crossRayL2 hv hw hvw f‖ ≤ (2 * Real.pi / ‖v - w‖) * ‖f‖ := by
  unfold crossRayL2
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := (cross_ray_cauchy_memLp hv hw hvw (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2.2
  have hC : 0 ≤ 2 * Real.pi / ‖v - w‖ := by positivity
  have hTop : ENNReal.ofReal (2 * Real.pi / ‖v - w‖) * eLpNorm f 2 rayMeasure ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hReal := ENNReal.toReal_mono hTop h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hReal

/-- The literal cross-ray integral as a bounded L² linear map. -/
def crossRayCauchyOperator {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ w) :
    CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  (show CauchyHalfRayL2 →ₗ[ℂ] CauchyHalfRayL2 from
    { toFun := crossRayL2 hv hw hvw
      map_add' := crossRayL2_add hv hw hvw
      map_smul' := crossRayL2_smul hv hw hvw }).mkContinuous
    (2 * Real.pi / ‖v - w‖) (norm_crossRayL2_le hv hw hvw)

/-- The bounded operator has the original Bochner integral representative. -/
theorem crossRayCauchyOperator_ae {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) (f : CauchyHalfRayL2) :
    (crossRayCauchyOperator hv hw hvw f : ℝ → ℂ) =ᵐ[rayMeasure]
      fun s : ℝ => ∫ t : ℝ in Ioi 0, ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t :=
  crossRayL2_ae hv hw hvw f

/-- The geometric separation of the true directions gives the operator norm. -/
theorem norm_crossRayCauchyOperator_le {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) : ‖crossRayCauchyOperator hv hw hvw‖ ≤ 2 * Real.pi / ‖v - w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact norm_crossRayL2_le hv hw hvw

end WP.Analysis.PainleveCauchyActual
