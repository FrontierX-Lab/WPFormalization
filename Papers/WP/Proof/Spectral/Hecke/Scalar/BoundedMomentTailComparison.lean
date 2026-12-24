import Mathlib.MeasureTheory.Integral.Layercake

/-! Layer cake with an integrable reference tail and a uniform additive
error, including the small thresholds where the comparison is absent. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeScalarProof

open Set MeasureTheory Filter
open scoped ENNReal

theorem bounded_moment_le_of_tail_comparison {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Y)
    (D : Ω → ℝ) (V : Y → ℝ) (B a β ε : ℝ)
    (hD : Measurable D) (hB : ∀ ω, 0 ≤ D ω ∧ D ω ≤ B)
    (hV : Integrable V ν) (hV₀ : 0 ≤ᵐ[ν] V) (ha : 0 ≤ a) (hcap : 0 ≤ B)
    (hβ : 0 ≤ β) (hε : 0 ≤ ε)
    (hTail : ∀ t ∈ Ioc a B, μ.real {ω | t < D ω} ≤ β * ν.real {y | t < V y} + ε) :
    (∫ ω, D ω ∂μ) ≤ a + β * (∫ y, V y ∂ν) + ε * B := by
  let T (t : ℝ) := μ.real {ω | t < D ω}
  let U (t : ℝ) := ν {y | t < V y}
  let L := (Ioc 0 a).indicator (fun _ : ℝ => (1:ℝ))
  let F := (Ioc 0 B).indicator (fun _ : ℝ => ε)
  have hU : Measurable U := (show Antitone U from fun _ _ h =>
    measure_mono (fun _ h' => h.trans_lt h')).measurable
  have hUT : IntegrableOn (fun t => (U t).toReal) (Ioi 0) := by
    apply integrable_toReal_of_lintegral_ne_top hU.aemeasurable
    rw [← lintegral_eq_lintegral_meas_lt ν hV₀ hV.aemeasurable]
    exact hV.lintegral_lt_top.ne
  have hUM (t : ℝ) : 0 ≤ (U t).toReal := ENNReal.toReal_nonneg
  have hI (q : ℝ) : volume (Ioc (0:ℝ) q) ≠ ∞ :=
    ((measure_mono Ioc_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top (μ:=volume))).ne
  have hL : Integrable L volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := hI a))
  have hF : Integrable F volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := hI B))
  have hDInt : Integrable D μ := by
    apply Integrable.of_bound hD.aestronglyMeasurable B
    exact Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hB ω).1] using (hB ω).2
  have hPoint (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : T t ≤ L t + β * (U t).toReal + F t := by
    have hL₀ : 0 ≤ L t := indicator_nonneg (fun _ _ => zero_le_one) _
    have hF₀ : 0 ≤ F t := indicator_nonneg (fun _ _ => hε) _
    have hU₀ : 0 ≤ β * (U t).toReal := mul_nonneg hβ (hUM t)
    by_cases hta : t ≤ a
    · rw [show L t = 1 from indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht,hta⟩) _]
      linarith only [show T t ≤ 1 from measureReal_le_one,hF₀,hU₀]
    · by_cases htB : t ≤ B
      · rw [show F t = ε from indicator_of_mem (show t ∈ Ioc 0 B from ⟨ht,htB⟩) _]
        have h := hTail t ⟨lt_of_not_ge hta,htB⟩
        change T t ≤ β * (U t).toReal + ε at h
        linarith only [h,hL₀]
      · have he : {ω | t < D ω} = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun ω hω => (not_le_of_gt hω) ((hB ω).2.trans (le_of_not_ge htB)))
        change μ.real {ω | t < D ω} ≤ _
        rw [he,measureReal_empty]
        positivity
  have hMaj := (hL.integrableOn.add (hUT.const_mul β)).add hF.integrableOn
  have hT : IntegrableOn T (Ioi (0:ℝ)) := by
    have hm : Measurable T := (show Antitone T from fun _ _ h =>
      measureReal_mono (fun _ h' => h.trans_lt h')).measurable
    refine hMaj.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ T t from measureReal_nonneg)]
    exact hPoint t ht
  have hLI : (∫ t in Ioi (0:ℝ), L t) = a := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ha]
  have hFI : (∫ t in Ioi (0:ℝ), F t) = ε*B := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hcap,mul_comm]
  rw [hDInt.integral_eq_integral_meas_lt (Eventually.of_forall fun ω => (hB ω).1)]
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), L t + β * (U t).toReal + F t :=
      setIntegral_mono_on hT hMaj measurableSet_Ioi hPoint
    _ = _ := by
      have h₁ := integral_add (f := fun t => L t+β*(U t).toReal) (g := F)
        (hL.integrableOn.add (hUT.const_mul β)) hF.integrableOn
      have h₂ := integral_add (f := L) (g := fun t => β*(U t).toReal) hL.integrableOn (hUT.const_mul β)
      rw [h₁,h₂,hLI,hFI,integral_const_mul]
      exact congrArg (fun x => a+β*x+ε*B) (hV.integral_eq_integral_meas_lt hV₀).symm

end WP.V5.Spectral.HeckeScalarProof
