import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNormalFlux

/-! The normal-flux lower estimate with explicit L¹ errors on the two sides of a slice. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.Spectral.RelativeGeodesic

open WP.Analysis.MetricRelaxation

private theorem one_le_const_add_average {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (hν₀ : ν univ ≠ 0) (hνtop : ν univ ≠ ⊤)
    (C : ℝ≥0∞) {g : X → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ᵐ x ∂ν, 1 ≤ C + g x) :
    1 ≤ C + (ν univ)⁻¹ * (∫⁻ x, g x ∂ν) := by
  have hmass : ν univ ≤ C * ν univ + ∫⁻ x, g x ∂ν := by
    have hlintegral := lintegral_mono_ae h
    rwa [lintegral_one, lintegral_add_right _ hg, lintegral_const] at hlintegral
  calc
    1 = (ν univ)⁻¹ * ν univ := (ENNReal.inv_mul_cancel hν₀ hνtop).symm
    _ ≤ (ν univ)⁻¹ * (C * ν univ + ∫⁻ x, g x ∂ν) := mul_le_mul_of_nonneg_left hmass zero_le
    _ = _ := by
      rw [mul_add, ← mul_left_comm C,
        ENNReal.inv_mul_cancel hν₀ hνtop, mul_one]

/-- A prescribed unit jump has normal flux at least one, with the error
controlled by the respective mean absolute errors on the two sides.
The comparison uses the actual local metric slope along the slice. -/
theorem one_le_normal_flux_add_average_errors {X : Type*} [MetricSpace X]
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {γ : ℝ → X} {K : ℝ≥0} (hK : 0 < K) (hγ : LipschitzWith K γ)
    {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    1 ≤ (K : ℝ≥0∞) * (∫⁻ s in Ioc a b, localSlope f (γ s)) +
      (ENNReal.ofReal (c - a))⁻¹ * (∫⁻ s in Ioo a c, ENNReal.ofReal |f (γ s)|) +
      (ENNReal.ofReal (b - c))⁻¹ * (∫⁻ s in Ioo c b, ENNReal.ofReal |f (γ s) - 1|) := by
  let u := f ∘ γ
  let bound := (K : ℝ≥0∞) * ∫⁻ s in Ioc a b, localSlope f (γ s)
  let errL : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal |u s|
  let errR : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal |u s - 1|
  let νL := volume.restrict (Ioo a c)
  let νR := volume.restrict (Ioo c b)
  have hu : Measurable u := (hf.comp hγ).continuous.measurable
  have hmL : Measurable errL := (continuous_abs.measurable.comp hu).ennreal_ofReal
  have hmR : Measurable errR :=
    (continuous_abs.measurable.comp (hu.sub measurable_const)).ennreal_ofReal
  have hmassL : νL univ = ENNReal.ofReal (c - a) := by
    exact (Measure.restrict_apply_univ _).trans Real.volume_Ioo
  have hmassR : νR univ = ENNReal.ofReal (b - c) := by
    exact (Measure.restrict_apply_univ _).trans Real.volume_Ioo
  have hposL : νL univ ≠ 0 := by
    rw [hmassL]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne'
  have hposR : νR univ ≠ 0 := by
    rw [hmassR]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcb)).ne'
  let meanL := (νL univ)⁻¹ * ∫⁻ s, errL s ∂νL
  have hpoint (s t : ℝ) (hs : s ∈ Ioo a c) (ht : t ∈ Ioo c b) :
      1 ≤ (bound + errR t) + errL s := by
    have hst : s ≤ t := hs.2.le.trans ht.1.le
    have hsubset : Ioc s t ⊆ Ioc a b :=
      fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht.2.le⟩
    have hflux : ENNReal.ofReal |u t - u s| ≤ bound :=
      (abs_normal_endpoint_diff_le_slope_integral hf hK hγ hst).trans
      (mul_le_mul_of_nonneg_left (lintegral_mono_set hsubset) zero_le)
    have htriangle : (1 : ℝ) ≤ |u t - u s| + |u t - 1| + |u s| := by
      calc
        1 = |(1 : ℝ) - 0| := by norm_num
        _ ≤ |(1 : ℝ) - u t| + |u t - 0| := abs_sub_le _ _ _
        _ ≤ |(1 : ℝ) - u t| + (|u t - u s| + |u s - 0|) :=
          add_le_add le_rfl (abs_sub_le (u t) (u s) 0)
        _ = _ := by
          rw [abs_sub_comm 1 (u t), sub_zero]
          ac_rfl
    have hENN := ENNReal.ofReal_le_ofReal htriangle
    rw [ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hENN
    exact hENN.trans (add_le_add (add_le_add hflux le_rfl) le_rfl)
  have hmeanL (t : ℝ) (ht : t ∈ Ioo c b) : 1 ≤ (bound + errR t) + meanL :=
    one_le_const_add_average νL hposL (hmassL ▸ ENNReal.ofReal_ne_top) (bound + errR t) hmL
      (by
        filter_upwards [self_mem_ae_restrict (measurableSet_Ioo : MeasurableSet (Ioo a c))]
          with s hs
        exact hpoint s t hs ht)
  have hboth : 1 ≤ (bound + meanL) + (νR univ)⁻¹ * (∫⁻ s, errR s ∂νR) :=
    one_le_const_add_average νR hposR (hmassR ▸ ENNReal.ofReal_ne_top) (bound + meanL) hmR
      (by
        filter_upwards [self_mem_ae_restrict (measurableSet_Ioo : MeasurableSet (Ioo c b))]
          with t ht
        simpa only [add_right_comm] using hmeanL t ht)
  simpa only [bound, meanL, hmassL, hmassR, νL, νR, errL, errR, u, Function.comp_apply] using hboth

end WP.Spectral.RelativeGeodesic
