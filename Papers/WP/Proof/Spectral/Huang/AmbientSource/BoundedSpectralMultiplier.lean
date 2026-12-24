import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bounded Borel multiplication on the coefficient space of the original
spectral transform. The transform will be used as an isometric embedding
because the two signed Eisenstein parameters have a scattering relation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral
open MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
  (ξ : Ω → ℝ) (hξ : Measurable ξ) (D : ℝ≥0) (hD : ∀ᵐ x ∂ν, |ξ x| ≤ D)

private def spectralLInfty : Lp ℂ ⊤ ν :=
  (memLp_top_of_bound
    ((Complex.continuous_ofReal.measurable.comp hξ).aestronglyMeasurable)
    D (hD.mono fun _ hx => by simpa only [Function.comp_apply,Complex.norm_real,Real.norm_eq_abs] using hx)).toLp
      (fun x => (ξ x : ℂ))

private theorem spectralLInfty_ae :
    (spectralLInfty ν ξ hξ D hD : Ω → ℂ) =ᵐ[ν] fun x => (ξ x : ℂ) :=
  MemLp.coeFn_toLp _

private theorem spectralLInfty_norm : ‖spectralLInfty ν ξ hξ D hD‖ ≤ D := by
  rw [Lp.norm_def, eLpNorm_congr_ae (spectralLInfty_ae ν ξ hξ D hD),eLpNorm_exponent_top]
  have h := eLpNormEssSup_le_of_ae_bound (μ := ν) (f := fun x : Ω => (ξ x : ℂ)) (C := (D : ℝ))
    (hD.mono fun _ hx => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal D.coe_nonneg)
  exact (Complex.continuous_ofReal.measurable.comp hξ).aestronglyMeasurable

/-- Multiplication by the actual real bounded Borel scalar on the
full coefficient measure, including the original signed continuous line. -/
def boundedSpectralL2Multiplier : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL ν ⊤ 2 2 (spectralLInfty ν ξ hξ D hD)

theorem boundedSpectralL2Multiplier_ae (f : Lp ℂ 2 ν) :
    (boundedSpectralL2Multiplier ν ξ hξ D hD f : Ω → ℂ) =ᵐ[ν]
      fun x => (ξ x : ℂ) * f x := by
  let a := spectralLInfty ν ξ hξ D hD
  have h := (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) a f
  filter_upwards [h,spectralLInfty_ae ν ξ hξ D hD] with x hMul hA
  change (boundedSpectralL2Multiplier ν ξ hξ D hD f) x =
      (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a x) (f x) at hMul
  rw [hMul]
  change a x * f x = _
  rw [hA]

theorem boundedSpectralL2Multiplier_norm :
    ‖boundedSpectralL2Multiplier ν ξ hξ D hD‖ ≤ D := by
  let B := (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)
  have hB : ‖B‖ ≤ 1 := by
    apply B.opNorm_le_bound₂ zero_le_one
    intro a b
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [norm_mul,one_mul]
  exact ((B.holderL ν ⊤ 2 2).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (B.norm_holderL_le.trans hB) (norm_nonneg _)).trans
      (by rw [one_mul]; exact spectralLInfty_norm ν ξ hξ D hD))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (J : E →ₗᵢ[ℂ] Lp ℂ 2 ν)

/-- Transport the real bounded multiplier back through the actual
isometric spectral transform of the closed operator. -/
def compressedSpectralL2Multiplier : E →L[ℂ] E :=
  J.toContinuousLinearMap.adjoint.comp
    ((boundedSpectralL2Multiplier ν ξ hξ D hD).comp J.toContinuousLinearMap)

theorem compressedSpectralL2Multiplier_norm :
    ‖compressedSpectralL2Multiplier ν ξ hξ D hD J‖ ≤ D := by
  let C := J.toContinuousLinearMap
  let M := boundedSpectralL2Multiplier ν ξ hξ D hD
  have hC : ‖C‖ ≤ 1 := C.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact (J.norm_map v).le
  have hAdj : ‖C.adjoint‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hC
  have hM := boundedSpectralL2Multiplier_norm ν ξ hξ D hD
  have hMC : ‖M.comp C‖ ≤ (D : ℝ)*1 := (M.opNorm_comp_le C).trans
    (mul_le_mul hM hC (norm_nonneg _) D.coe_nonneg)
  calc
    _ ≤ ‖C.adjoint‖ * ‖M.comp C‖ := C.adjoint.opNorm_comp_le _
    _ ≤ 1 * ((D : ℝ)*1) := mul_le_mul hAdj hMC (norm_nonneg _) zero_le_one
    _ = _ := by simp

/-- The exact quadratic form in the original normalized coefficient
measure, valid for every real bounded Borel scalar. -/
theorem compressedSpectralL2Multiplier_quadratic (v : E) :
    inner ℂ v (compressedSpectralL2Multiplier ν ξ hξ D hD J v) =
      ((∫ x, ξ x * ‖J v x‖^2 ∂ν : ℝ) : ℂ) := by
  unfold compressedSpectralL2Multiplier
  rw [comp_apply,comp_apply,ContinuousLinearMap.adjoint_inner_right,MeasureTheory.L2.inner_def,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [boundedSpectralL2Multiplier_ae ν ξ hξ D hD (J v)] with x hx
  change inner ℂ (J v x) ((boundedSpectralL2Multiplier ν ξ hξ D hD (J v)) x) = _
  rw [hx]
  change inner ℂ (J v x) ((ξ x : ℂ) • J v x) = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

/-- The quadratic identity determines the physical multiplier uniquely.
This identifies the bounded Borel readout with the usual continuous
functional calculus wherever the latter has the same spectral scalar. -/
theorem compressedSpectralL2Multiplier_eq_of_quadratic (T : E →L[ℂ] E)
    (hT : ∀ v : E, inner ℂ v (T v) = ((∫ x, ξ x * ‖J v x‖^2 ∂ν : ℝ) : ℂ)) :
    T = compressedSpectralL2Multiplier ν ξ hξ D hD J := by
  let M := compressedSpectralL2Multiplier ν ξ hξ D hD J
  have h : T.toLinearMap = M.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro v
    have hq : inner ℂ v (T v) = inner ℂ v (M v) :=
      (hT v).trans (compressedSpectralL2Multiplier_quadratic ν ξ hξ D hD J v).symm
    change inner ℂ (T v) v = inner ℂ (M v) v
    rw [← inner_conj_symm (T v) v, ← inner_conj_symm (M v) v, hq]
  ext v
  exact congrArg (fun L : E →ₗ[ℂ] E => L v) h

end WP.V5.AmbientSpectral
