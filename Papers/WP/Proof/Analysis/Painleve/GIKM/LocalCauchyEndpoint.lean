import Papers.WP.Proof.Analysis.Painleve.GIKM.LocalCurvedCauchyDensity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Endpoint control of the logarithmic primitives for the actual Cauchy arcs. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter Set
open scoped Topology

private lemma norm_complex_log_le (z : ℂ) : ‖log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  have h := norm_le_abs_re_add_abs_im (log z)
  rw [log_re, log_im] at h
  exact h.trans (add_le_add le_rfl (abs_arg_le_pi z))

/-- Vanishing of a complex variable times its principal logarithm at zero. -/
theorem tendsto_mul_complexLog_zero :
    Tendsto (fun z : ℂ => z * log z) (𝓝 0) (𝓝 0) := by
  have hNorm : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.continuousAt.tendsto (x := (0 : ℂ))
  have hReal : Tendsto (fun z : ℂ => ‖z‖ * Real.log ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.continuous_mul_log.tendsto 0).comp hNorm
  have hBound : Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi)
      (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, zero_mul, add_zero] using hReal.abs.add (hNorm.mul_const Real.pi)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun z => ?_) hBound
  rw [norm_mul]
  calc
    _ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) :=
      mul_le_mul_of_nonneg_left (norm_complex_log_le z) (norm_nonneg _)
    _ = _ := by rw [mul_add, abs_mul, abs_of_nonneg (norm_nonneg z)]

/-- A vanishing factor suppresses the logarithm of an argument tending to a nonzero point,
including when the limiting point lies on the logarithmic cut. -/
theorem tendsto_mul_complexLog_of_ne_zero {T : Type*} {l : Filter T} {f g : T → ℂ} {p : ℂ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 0)) (hp : p ≠ 0) :
    Tendsto (fun z => g z * log (f z)) l (𝓝 0) := by
  have hR : Tendsto (fun z => |Real.log ‖f z‖| + Real.pi) l
      (𝓝 (|Real.log ‖p‖| + Real.pi)) :=
    (((Real.continuousAt_log (norm_ne_zero_iff.mpr hp)).tendsto.comp hf.norm).abs).add_const _
  have hB : Tendsto (fun z => ‖g z‖ * (|Real.log ‖f z‖| + Real.pi)) l (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hg.norm.mul hR
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun z => ?_) hB
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_complex_log_le (f z)) (norm_nonneg _)

/-- The logarithmic primitive grows slower than a pole at the first endpoint. -/
theorem tendsto_mul_localStraightCauchyLog_start {a b ε : ℝ} (hab : a ≠ b) (hε : ε ≠ 0) :
    Tendsto (fun z : ℂ => (z - (a : ℂ)) * localStraightCauchyLog a b ε z)
      (𝓝 (a : ℂ)) (𝓝 0) := by
  let e : ℂ := (ε : ℂ) * I
  have he : e ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hε) I_ne_zero
  have hId : Tendsto (fun z : ℂ => z) (𝓝 (a : ℂ)) (𝓝 (a : ℂ)) := tendsto_id
  have hD : Tendsto (fun z : ℂ => z - (a : ℂ)) (𝓝 (a : ℂ)) (𝓝 0) := by
    simpa only [sub_self] using (hId.sub_const (a : ℂ))
  have hA : Tendsto (fun z : ℂ => ((a : ℂ) - z) * e) (𝓝 (a : ℂ)) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using ((hId.const_sub (a : ℂ)).mul_const e)
  have hB : Tendsto (fun z : ℂ => ((b : ℂ) - z) * e) (𝓝 (a : ℂ))
      (𝓝 (((b : ℂ) - (a : ℂ)) * e)) := (hId.const_sub (b : ℂ)).mul_const e
  have hB₀ : ((b : ℂ) - (a : ℂ)) * e ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (ofReal_injective.ne hab.symm)) he
  have hFirst := tendsto_mul_complexLog_of_ne_zero hB hD hB₀
  have hSecond : Tendsto (fun z : ℂ => (z - (a : ℂ)) * log (((a : ℂ) - z) * e))
      (𝓝 (a : ℂ)) (𝓝 0) := by
    have h := (tendsto_mul_complexLog_zero.comp hA).const_mul (-e⁻¹)
    rw [mul_zero] at h
    refine h.congr fun z => ?_
    change -e⁻¹ * ((((a : ℂ) - z) * e) * log (((a : ℂ) - z) * e)) = _
    field_simp <;> ring
  have h := hFirst.sub hSecond
  rw [sub_zero] at h
  refine h.congr fun z => ?_
  simp only [localStraightCauchyLog, e, ← mul_sub]

/-- The logarithmic primitive grows slower than a pole at the second endpoint. -/
theorem tendsto_mul_localStraightCauchyLog_end {a b ε : ℝ} (hab : a ≠ b) (hε : ε ≠ 0) :
    Tendsto (fun z : ℂ => (z - (b : ℂ)) * localStraightCauchyLog a b ε z)
      (𝓝 (b : ℂ)) (𝓝 0) := by
  have h := (tendsto_mul_localStraightCauchyLog_start hab.symm hε).neg
  rw [neg_zero] at h
  refine h.congr fun z => ?_
  simp only [localStraightCauchyLog, ← mul_neg, neg_sub]

/-- The two analytic-chord logarithms in the curved primitive have no pole
at the first endpoint. -/
theorem tendsto_mul_localCurvedCauchyLog_start {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) {a b ε : ℝ} {k : ℂ}
    (ha : (a : ℂ) ∈ U) (hb : (b : ℂ) ∈ U) (hab : a ≠ b) (hε : ε ≠ 0)
    (hA : dslope φ (a : ℂ) (a : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (a : ℂ) / k ≠ 0) :
    Tendsto (fun z : ℂ => (z - (a : ℂ)) * localCurvedCauchyLog φ k a b ε z)
      (𝓝 (a : ℂ)) (𝓝 0) := by
  have hId : Tendsto (fun z : ℂ => z) (𝓝 (a : ℂ)) (𝓝 (a : ℂ)) := tendsto_id
  have hD : Tendsto (fun z : ℂ => z - (a : ℂ)) (𝓝 (a : ℂ)) (𝓝 0) := by
    simpa only [sub_self] using (hId.sub_const (a : ℂ))
  have hF (t : ℂ) (ht : t ∈ U) : ContinuousAt (fun z => dslope φ t z / k) (a : ℂ) :=
    (((differentiableOn_dslope (hU.mem_nhds ht)).2 hφ).differentiableAt
      (hU.mem_nhds ha)).continuousAt.div_const _
  have hFirst := tendsto_mul_complexLog_of_ne_zero (hF _ ha).tendsto hD hA
  have hSecond := tendsto_mul_complexLog_of_ne_zero (hF _ hb).tendsto hD hB
  have h := ((tendsto_mul_localStraightCauchyLog_start hab hε).add hSecond).sub hFirst
  rw [zero_add, sub_zero] at h
  refine h.congr fun z => ?_
  simp only [localCurvedCauchyLog, mul_sub, mul_add]

/-- The curved logarithmic primitive also has slower-than-pole growth at the last endpoint. -/
theorem tendsto_mul_localCurvedCauchyLog_end {φ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) {a b ε : ℝ} {k : ℂ}
    (ha : (a : ℂ) ∈ U) (hb : (b : ℂ) ∈ U) (hab : a ≠ b) (hε : ε ≠ 0)
    (hA : dslope φ (a : ℂ) (b : ℂ) / k ≠ 0)
    (hB : dslope φ (b : ℂ) (b : ℂ) / k ≠ 0) :
    Tendsto (fun z : ℂ => (z - (b : ℂ)) * localCurvedCauchyLog φ k a b ε z)
      (𝓝 (b : ℂ)) (𝓝 0) := by
  have h := (tendsto_mul_localCurvedCauchyLog_start hU hφ hb ha hab.symm hε hB hA).neg
  rw [neg_zero] at h
  apply h.congr
  intro z
  simp only [localCurvedCauchyLog, localStraightCauchyLog]
  ring

end WP.Analysis
