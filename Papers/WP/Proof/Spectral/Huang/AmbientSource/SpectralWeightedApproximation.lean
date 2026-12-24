import Papers.WP.Proof.Spectral.Huang.AmbientSource.BoundedSpectralMultiplier
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Approximation on the image of a spectral transform uses the finite
spectral measure weighted by the squared coefficients of a fixed vector. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open MeasureTheory Set Polynomial
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {K : Type*} [MeasurableSpace K]
  (s : Ω → K) (hs : Measurable s) (z : Lp ℂ 2 ν)

private theorem coefficient_norm_sq_integrable :
    Integrable (fun t => ‖z t‖^2) ν := by
  have h := (L2.integrable_inner (𝕜 := ℂ) z z).norm
  simpa only [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] using h

private theorem complex_coefficient_norm_sq_integral (w : Lp ℂ 2 ν) :
    ‖w‖^2 = ∫ t, ‖w t‖^2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) w w)]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change RCLike.re (inner ℂ (w t) (w t)) = ‖w t‖^2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖w t‖ : ℝ) : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re]

/-- The finite spectral measure for a vector records its exact total
energy density before pushing forward to the bounded coordinate. -/
def spectralVectorMeasure : Measure K :=
  (ν.withDensity (fun t => ((‖z t‖₊^2 : ℝ≥0) : ℝ≥0∞))).map s

include hs in
theorem spectralVectorMeasure_finite : IsFiniteMeasure (spectralVectorMeasure s z) := by
  constructor
  rw [spectralVectorMeasure, Measure.map_apply hs MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := coefficient_norm_sq_integrable z
  have he (t : Ω) : ((‖z t‖₊^2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖z t‖^2) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := ‖z t‖₊^2), NNReal.coe_pow]
    rfl
  simp only [he]
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun t => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

include hs in
theorem integral_spectralVectorMeasure (f : K → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂spectralVectorMeasure s z) = ∫ t, ‖z t‖^2 * f (s t) ∂ν := by
  have hDensity : Measurable (fun t => ‖z t‖₊^2) := (Lp.stronglyMeasurable z).measurable.nnnorm.pow_const _
  rw [spectralVectorMeasure, integral_map hs.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hDensity]
  rfl

variable (a b : K → ℝ) (ha : Measurable a) (hb : Measurable b)
  (Da Db : ℝ≥0) (hDa : ∀ y, |a y| ≤ Da) (hDb : ∀ y, |b y| ≤ Db)

local notation "Ma" => boundedSpectralL2Multiplier ν (a ∘ s) (ha.comp hs) Da
  (ae_of_all ν fun t => hDa (s t))
local notation "Mb" => boundedSpectralL2Multiplier ν (b ∘ s) (hb.comp hs) Db
  (ae_of_all ν fun t => hDb (s t))

/-- The squared error after acting on a fixed coefficient vector is the
original scalar L² error for its finite spectral vector measure. -/
theorem boundedSpectralL2Multiplier_weighted_norm_sq :
    ‖Ma z - Mb z‖^2 = ∫ y, (a y - b y)^2 ∂spectralVectorMeasure s z := by
  rw [complex_coefficient_norm_sq_integral, integral_spectralVectorMeasure s hs z
    (fun y => (a y - b y)^2) ((ha.sub hb).pow_const 2)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Ma z) (Mb z),
    boundedSpectralL2Multiplier_ae ν (a ∘ s) (ha.comp hs) Da (ae_of_all ν fun t => hDa (s t)) z,
    boundedSpectralL2Multiplier_ae ν (b ∘ s) (hb.comp hs) Db (ae_of_all ν fun t => hDb (s t)) z]
    with t hSub hA hB
  rw [hSub, Pi.sub_apply,hA,hB]
  change ‖((a (s t) : ℝ) : ℂ) * z t - ((b (s t) : ℝ) : ℂ) * z t‖^2 = _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_comm]

section Approximation

variable {ι : Type*} [MeasurableSpace ι] (σ : Measure ι)
local notation "I" => Icc (0 : ℝ) 1
local notation "pc" => Polynomial.toContinuousMapOnAlgHom I

private theorem real_coefficient_norm_sq_integral (μ : Measure I) (v : Lp ℝ 2 μ) :
    ‖v‖^2 = ∫ u, ‖v u‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
  change (∫ u, inner ℝ (v u) (v u) ∂μ) = _
  apply integral_congr_ae
  exact ae_of_all _ fun u => (norm_sq_eq_re_inner (𝕜 := ℝ) (v u)).symm

/-- Every bounded Borel multiplier on a fixed coefficient vector is an
L² limit of polynomial multipliers of the same spectral coordinate. -/
theorem boundedSpectralL2Multiplier_approx_polynomial
    (s : ι → I) (hs : Measurable s) (v : Lp ℂ 2 σ)
    (f : I → ℝ) (hf : Measurable f) (D : ℝ≥0) (hD : ∀ x, |f x| ≤ D)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : Polynomial ℝ,
      ‖boundedSpectralL2Multiplier σ (f ∘ s) (hf.comp hs) D
           (ae_of_all σ fun t => hD (s t)) v -
        boundedSpectralL2Multiplier σ ((pc q) ∘ s) ((pc q).continuous.measurable.comp hs)
           ‖pc q‖₊ (ae_of_all σ fun t => (pc q).norm_coe_le_norm (s t)) v‖ < ε := by
  let μ := spectralVectorMeasure s v
  let : IsFiniteMeasure μ := spectralVectorMeasure_finite s hs v
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ℓ := ContinuousMap.toLp 2 μ ℝ (E := ℝ)
  have hDenseC : DenseRange (pc : Polynomial ℝ → C(I,ℝ)) := by
    rw [DenseRange, dense_iff_closure_eq, ← polynomialFunctions_coe, ← Subalgebra.topologicalClosure_coe,
      polynomialFunctions.topologicalClosure]
    rfl
  have hd : DenseRange (fun q : Polynomial ℝ => ℓ (pc q)) :=
    (ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).comp hDenseC ℓ.continuous
  have hm : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable D
    (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hD x)
  let g := hm.toLp f
  obtain ⟨_,⟨q,rfl⟩,hNear⟩ := Metric.mem_closure_iff.mp (hd g) ε hε
  refine ⟨q,?_⟩
  let p := pc q
  let F := boundedSpectralL2Multiplier σ (f ∘ s) (hf.comp hs) D (ae_of_all σ fun t => hD (s t)) v
  let P := boundedSpectralL2Multiplier σ (p ∘ s) (p.continuous.measurable.comp hs) ‖p‖₊
    (ae_of_all σ fun t => p.norm_coe_le_norm (s t)) v
  have hCmp : ‖F-P‖^2 = ‖g-ℓ p‖^2 := by
    rw [boundedSpectralL2Multiplier_weighted_norm_sq s hs v f p hf p.continuous.measurable
      D ‖p‖₊ hD p.norm_coe_le_norm, real_coefficient_norm_sq_integral μ (g-ℓ p)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub g (ℓ p), hm.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ p]
      with t hSub hF hP
    rw [hSub,Pi.sub_apply,hF,hP,Real.norm_eq_abs,sq_abs]
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).mp hCmp
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at he
  rw [dist_eq_norm] at hNear
  exact he.trans_lt hNear

end Approximation

end WP.V5.AmbientSpectral
