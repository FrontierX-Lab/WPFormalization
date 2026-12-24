import Papers.WP.Proof.Analysis.Painleve.CCH.ActualReciprocalRenormalizedLimit
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The genuine finite part of the unchanged actual period, on the imaginary energy ray. -/
noncomputable section
namespace WP.Analysis.PainleveActualFrobenius
open Complex Set Filter PainleveNativeElliptic PainleveNativeLowerContour
open PainleveReciprocalRenormalization
open scoped Topology

def actualPeriodFiniteCoefficient : ℂ := -1 / 2 - (Real.log 24 : ℂ) + (Real.pi : ℂ) / 2 * I

def actualRayFiniteNumerator (t : ℝ) : ℂ :=
  nativeLowerContourPeriod ((t : ℂ) * I) + 24 / 5 -
    ((t : ℂ) * I / 2) * log ((t : ℂ) * I)

lemma actualRayFiniteNumerator_zero : actualRayFiniteNumerator 0 = 0 := by
  norm_num [actualRayFiniteNumerator, nativeLowerContourPeriod_zero_value]

lemma imaginary_mul_clog_zero_limit :
    Tendsto (fun t : ℝ => ((t : ℂ) * I) * log ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hlog : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => ((t * Real.log t : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlog
  have hh := (hc.mul_const I).add (hreal.mul_const (I * (Real.pi : ℂ) / 2 * I))
  simp only [zero_mul, zero_add] at hh
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact hh.congr' (hpos.mono fun t ht => by
    dsimp only
    rw [imaginary_energy_log ht]
    push_cast
    ring)

lemma actualRayFiniteNumerator_zero_limit :
    Tendsto actualRayFiniteNumerator (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hh := (nativeLowerContourPeriod_imaginary_zero_limit_value.add_const (24 / 5 : ℂ)).sub
    (imaginary_mul_clog_zero_limit.div_const 2)
  convert hh using 1
  · funext t
    unfold actualRayFiniteNumerator
    ring
  · norm_num

lemma actualRayFiniteNumerator_hasDerivAt {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 6) :
    HasDerivAt actualRayFiniteNumerator
      (I / 2 * (nativeLowerContourReciprocalPeriod ((t : ℂ) * I) -
        log ((t : ℂ) * I) - 1)) t := by
  have hmem : (t : ℂ) * I ∈ lowerContourDomain :=
    PainleveNativePeriodBasis.nativeImaginaryEnergy_mem ht ht'
  have he : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const I).comp_ofReal)
  have hJ := ((nativeLowerContourPeriod_hasDerivAt hmem).comp t he).add_const (24 / 5 : ℂ)
  have hsl : (t : ℂ) * I ∈ slitPlane := Or.inr (by simpa using ht.ne')
  have hlog := he.clog_real hsl
  have hh := hJ.sub ((he.div_const 2).mul hlog)
  convert hh using 1
  · rfl
  · field_simp [Complex.ofReal_ne_zero.mpr ht.ne', I_ne_zero]
    ring

lemma actualRayFiniteNumerator_deriv_zero_limit :
    Tendsto (deriv actualRayFiniteNumerator) (𝓝[>] (0 : ℝ))
      (𝓝 (I * actualPeriodFiniteCoefficient)) := by
  have hh := (actual_reciprocal_renormalized_limit.sub_const (1 : ℂ)).const_mul (I / 2)
  have he : I / 2 * (((-2 * Real.log 24 : ℝ) : ℂ) + (Real.pi : ℂ) * I - 1) =
      I * actualPeriodFiniteCoefficient := by
    unfold actualPeriodFiniteCoefficient
    push_cast
    ring
  rw [he] at hh
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 6) :=
    Ioo_mem_nhdsGT (by norm_num)
  exact hh.congr' (hsmall.mono fun t ht =>
    (actualRayFiniteNumerator_hasDerivAt ht.1 ht.2).deriv.symm)

/-- Exact original period; no finite-part/ODE/matching hypothesis is added. -/
theorem actualPeriod_imaginary_finite_part :
    Tendsto (fun t : ℝ =>
      (nativeLowerContourPeriod ((t : ℂ) * I) + (24 / 5 : ℂ) -
        ((t : ℂ) * I / 2) * log ((t : ℂ) * I)) / ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 actualPeriodFiniteCoefficient) := by
  have hd : HasDerivWithinAt actualRayFiniteNumerator (I * actualPeriodFiniteCoefficient)
      (Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Ioo (0 : ℝ) (1 / 6))
    · exact fun t ht =>
        (actualRayFiniteNumerator_hasDerivAt ht.1 ht.2).differentiableAt.differentiableWithinAt
    · rw [ContinuousWithinAt, actualRayFiniteNumerator_zero]
      exact actualRayFiniteNumerator_zero_limit.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · exact Ioo_mem_nhdsGT (by norm_num)
    · exact actualRayFiniteNumerator_deriv_zero_limit
  have hh := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hn : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
  rw [hn] at hh
  have hdiv := hh.div_const I
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope actualRayFiniteNumerator 0 t / I = actualRayFiniteNumerator t / ((t : ℂ) * I) :=
    hpos.mono fun t ht => by
      simp only [slope_def_module, actualRayFiniteNumerator_zero, sub_zero,
        Complex.real_smul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr ht.ne', I_ne_zero]
  have hlim := hdiv.congr' heq
  have he : I * actualPeriodFiniteCoefficient / I = actualPeriodFiniteCoefficient := by
    field_simp
  rw [he] at hlim
  exact hlim

end WP.Analysis.PainleveActualFrobenius
