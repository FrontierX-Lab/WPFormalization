import Papers.WP.Proof.Spectral.Funnel.PinchingProof.Application
import Papers.WP.Proof.Spectral.Hecke.Profile.HeckeScalarBasics
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The actual parameter family, restricted to its genuine right half-plane.
Schulze continuity is consumed only in its precise normalized form Z/D. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
open scoped NNReal
namespace WP.V5.Spectral.ZetaParameter
open WP.V5.Spectral ModelZeta PinchingProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open Set Complex MeasureTheory

abbrev RightPlane := {z : ℂ // 1 / 2 < z.re}

lemma waist_factor_joint_measurable :
    Measurable (fun p : Waist × RightPlane => waistFactor p.1.val p.2.val) := by
  unfold waistFactor waistBaseFactor
  apply Measurable.tprod
  intro j
  fun_prop

lemma normalized_zeta_joint_continuous (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    Continuous (fun p : Waist × RightPlane => Z p.1 p.2.val / waistFactor p.1.val p.2.val) := by
  obtain ⟨Zall, _hAll, hpos, hJoint⟩ := actual_positive_continuation_extends_jointly Z hZ
  let i : Waist × RightPlane → ℝ≥0 × ℂ := fun p => (⟨p.1.val, p.1.property.le⟩, p.2.val)
  have hi : Continuous i := by
    dsimp [i]
    fun_prop
  have hmap : ∀ p : Waist × RightPlane, i p ∈ {q : ℝ≥0 × ℂ | 1 / 2 < q.2.re} :=
    fun p => p.2.property
  have hc := hJoint.comp_continuous hi hmap
  convert hc using 1
  funext p
  dsimp [i]
  rw [hpos p.1, SchulzeExact.positive_edge_eq]

lemma actual_zeta_joint_measurable (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    Measurable (fun p : Waist × RightPlane => Z p.1 p.2.val) := by
  have hm := (normalized_zeta_joint_continuous Z hZ).measurable.mul waist_factor_joint_measurable
  have he : (fun p : Waist × RightPlane =>
      (Z p.1 p.2.val / waistFactor p.1.val p.2.val) * waistFactor p.1.val p.2.val) =
      (fun p : Waist × RightPlane => Z p.1 p.2.val) := by
    funext p
    exact div_mul_cancel₀ _ (waist_factor_ne_zero p.1.val p.1.property p.2.val (by
      change 0 < p.2.val.re
      linarith [p.2.property]))
  change Measurable (fun p : Waist × RightPlane =>
    (Z p.1 p.2.val / waistFactor p.1.val p.2.val) * waistFactor p.1.val p.2.val) at hm
  rw [he] at hm
  exact hm

lemma model_exponent_continuous : Continuous (fun s : Waist => modelExponent s.val) := by
  apply WP.V5.Spectral.HeckeProfileProof.heckeExponent_continuousOn.comp_continuous
    (show Continuous (fun s : Waist => 2 * Real.cosh (s.val / 4)) by fun_prop)
  intro s
  change 2 ≤ 2 * Real.cosh (s.val / 4)
  nlinarith [Real.one_le_cosh (s.val / 4)]

lemma model_exponent_complex_continuous :
    Continuous (fun s : Waist => (modelExponent s.val : ℂ)) :=
  Complex.continuous_ofReal.comp model_exponent_continuous

end WP.V5.Spectral.ZetaParameter
