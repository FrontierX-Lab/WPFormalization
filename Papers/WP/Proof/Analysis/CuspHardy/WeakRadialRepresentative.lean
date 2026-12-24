import Papers.WP.Proof.Analysis.CuspHardy.HalfLine
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The absolutely continuous radial representative on a physical finite interval. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CuspHardy

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A strong limit of physical radial values and their first derivatives has
an actual absolutely continuous representative with that weak derivative. -/
theorem radial_representative_of_strong_L2_limit (R : ℝ) (hR : 0 < R)
    (f d : ℝ → ℝ) (seq dseq : ℕ → ℝ → ℝ)
    (hd : MemLp d 2 (volume.restrict (Ioc 0 R)))
    (hds : ∀ n, MemLp (dseq n) 2 (volume.restrict (Ioc 0 R)))
    (hderiv : ∀ n u, u ∈ Icc 0 R → HasDerivAt (seq n) (dseq n u) u)
    (hconv : Tendsto (fun n => eLpNorm (seq n-f) 2 (volume.restrict (Ioc 0 R))) atTop (𝓝 0))
    (hdconv : Tendsto (fun n => eLpNorm (dseq n-d) 2 (volume.restrict (Ioc 0 R))) atTop (𝓝 0)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 R ∧
      F =ᵐ[volume.restrict (Ioc 0 R)] f ∧
      deriv F =ᵐ[volume.restrict (Ioc 0 R)] d := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  have hμ₀ : μ univ ≠ 0 := by
    simpa [μ, Real.volume_Ioc] using (ENNReal.ofReal_pos.mpr hR).ne'
  let : NeZero μ := ⟨fun h => hμ₀ (by simp [h])⟩
  let K : ℝ≥0∞ := (μ univ) ^ (1 / 2 : ℝ)
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)
  have he (n : ℕ) : Integrable (dseq n-d) μ :=
    ((hds n).sub hd).integrable (by norm_num)
  have hnorm : Tendsto (fun n => eLpNorm (dseq n-d) 1 μ) atTop (𝓝 0) := by
    have hv := ENNReal.Tendsto.mul_const hdconv (Or.inr hK)
    rw [zero_mul] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
    simpa only [K, ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one,
      show (1 : ℝ)-1/2=1/2 by norm_num] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
        (by norm_num) (he n).aestronglyMeasurable
  have hintegral : Tendsto (fun n => ∫ x, ‖dseq n x-d x‖ ∂μ) atTop (𝓝 0) := by
    have hlim := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hnorm
    simp only [Function.comp_def, ENNReal.toReal_zero] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro n
    change (eLpNorm (dseq n-d) 1 μ).toReal = ∫ x, ‖dseq n x-d x‖ ∂μ
    rw [eLpNorm_one_eq_lintegral_enorm (he n).aestronglyMeasurable]
    exact (integral_norm_eq_lintegral_enorm (he n).aestronglyMeasurable).symm
  have hI : IntervalIntegrable d volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact hd.integrable (by norm_num)
  have hIn (n : ℕ) : IntervalIntegrable (dseq n) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact (hds n).integrable (by norm_num)
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, d t
  let Pn (n : ℕ) (x : ℝ) := ∫ t in (0 : ℝ)..x, dseq n t
  have hprim (x : ℝ) (hx : x ∈ Icc 0 R) : Tendsto (fun n => Pn n x) atTop (𝓝 (P x)) := by
    have hsub : uIcc 0 x ⊆ uIcc 0 R := by
      rw [uIcc_of_le hx.1, uIcc_of_le hR.le]
      exact Icc_subset_Icc le_rfl hx.2
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hintegral
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    change ‖(∫ t in (0 : ℝ)..x, dseq n t)-(∫ t in (0 : ℝ)..x, d t)‖ ≤ _
    rw [← intervalIntegral.integral_sub ((hIn n).mono_set hsub) (hI.mono_set hsub)]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    rw [intervalIntegral.integral_of_le hx.1]
    exact setIntegral_mono_set (he n).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Ioc_subset_Ioc le_rfl hx.2).eventuallySubset
  obtain ⟨ns,hns,hAe⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv).exists_seq_tendsto_ae
  have hPts := hAe.and (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  obtain ⟨x₀,hx₀,hmem⟩ := hPts.exists
  let c := f x₀-P x₀
  let F : ℝ → ℝ := fun x => c+P x
  have hEq (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 R) : Pn n x = seq n x-seq n 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((hIn n).mono_set ?_)
    · intro u hu
      rw [uIcc_of_le hx.1] at hu
      exact hderiv n u ⟨hu.1,hu.2.trans hx.2⟩
    · rw [uIcc_of_le hx.1,uIcc_of_le hR.le]
      exact Icc_subset_Icc le_rfl hx.2
  have hzero : Tendsto (fun n => seq (ns n) 0) atTop (𝓝 c) := by
    have hh := hx₀.sub ((hprim x₀ ⟨hmem.1.le,hmem.2⟩).comp hns.tendsto_atTop)
    exact hh.congr' (Eventually.of_forall fun n => by
      change seq (ns n) x₀-Pn (ns n) x₀ = seq (ns n) 0
      rw [hEq _ _ ⟨hmem.1.le,hmem.2⟩]
      ring)
  refine ⟨F,?_,?_,?_⟩
  · have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 R := by
      exact (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 R)).absolutelyContinuousOnInterval
    have hPrim : AbsolutelyContinuousOnInterval P 0 R :=
      hI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hR.le])
    exact hc.fun_add hPrim
  · filter_upwards [hPts] with x hboth
    obtain ⟨hfx,hx⟩ := hboth
    have hF := hzero.add ((hprim x ⟨hx.1.le,hx.2⟩).comp hns.tendsto_atTop)
    exact tendsto_nhds_unique (hF.congr' (Eventually.of_forall fun n => by
      change seq (ns n) 0+Pn (ns n) x = seq (ns n) x
      rw [hEq _ _ ⟨hx.1.le,hx.2⟩]
      ring)) hfx
  · filter_upwards [ae_restrict_of_ae hI.ae_hasDerivAt_integral,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hx'
    have hu : x ∈ uIcc 0 R := by simpa [uIcc_of_le hR.le] using
      (show x ∈ Icc 0 R from ⟨hx'.1.le,hx'.2⟩)
    exact ((hx hu 0 (by simp [hR.le])).const_add c).deriv

end WP.V5.Spectral.CuspHardy
