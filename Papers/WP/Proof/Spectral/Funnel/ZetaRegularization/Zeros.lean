import Papers.WP.Proof.Spectral.Funnel.PinchingProof.Application

/-! Actual zero/simple-zero data derived from the precise FULL spectral
factorization. No BJP divisor hypothesis or new classical leaf is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ZetaRegularization
open WP WP.External WP.V5.Spectral ModelZeta PinchingProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set Complex Filter
open scoped _root_.Topology

section Slices
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include D F hZ


lemma actual_holomorphic_factor_exists_of_slices :
    ∃ R : Waist → ℂ → ℂ, ∀ s : Waist,
      AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), R s z ≠ 0 ∧
        Z s z = waistFactor s.val z * spectralFactor s.val z * R s z := by
  obtain ⟨_hf, R, hR, _hb⟩ := actual_positive_full_small_regularization F Z hZ
  refine ⟨R, ?_⟩
  intro s
  refine ⟨(hR s).1, ?_⟩
  intro z hz
  have hh := (hR s).2 z hz
  refine ⟨hh.1, ?_⟩
  rw [SchulzeFactors.source_three_phantom_factor s.val s.property z,
    SchulzeFactors.actual_small_spectral_polynomial_of_slices D
      (SchulzeExact.positiveFamily F) s z] at hh
  exact hh.2

/-- The true spectral zero is simple and no other right-half-plane zero
occurs, entirely from the already approved full-N factor and OWN beta1. -/
theorem actual_zeta_zero_data_of_slices :
    ∀ s : Waist, Z s (modelExponent s.val) = 0 ∧
      deriv (Z s) (modelExponent s.val) ≠ 0 ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) → Z s z ≠ 0 := by
  obtain ⟨R, hR⟩ := actual_holomorphic_factor_exists_of_slices D F Z hZ
  intro s
  let d : ℂ := modelExponent s.val
  have hd := actual_model_exponent_gt_half s
  have hdp : d ∈ rightHalfPlane (1 / 2) := hd
  have hz0 : Z s d = 0 := by
    rw [((hR s).2 d hdp).2]
    simp only [d, spectral_factor_at_exponent, mul_zero, zero_mul]
  have hDd : DifferentiableAt ℂ (waistFactor s.val) d :=
    ((waist_factor_differentiableOn s.val s.property) d (by
      change 0 < d.re; have h : 1 / 2 < d.re := hdp; linarith)).differentiableAt
      ((rightHalfPlane_isOpen 0).mem_nhds (by
        change 0 < d.re; have h : 1 / 2 < d.re := hdp; linarith))
  have hRd := ((hR s).1 d hdp).differentiableAt
  have hp := (hDd.hasDerivAt.mul (spectral_factor_hasDerivAt s.val d)).mul hRd.hasDerivAt
  have hlocal : Z s =ᶠ[𝓝 d] (fun q => waistFactor s.val q * spectralFactor s.val q * R s q) := by
    filter_upwards [(rightHalfPlane_isOpen (1 / 2)).mem_nhds hdp] with q hq
    exact ((hR s).2 q hq).2
  have hder : deriv (Z s) d = waistFactor s.val d * (2 * d - 1) * R s d := by
    rw [hlocal.deriv_eq]
    change deriv (waistFactor s.val * spectralFactor s.val * R s) d = _
    rw [hp.deriv]
    simp only [Pi.mul_apply, d, spectral_factor_at_exponent, mul_zero, zero_mul, zero_add, add_zero]
  have hD0 := waist_factor_ne_zero s.val s.property d (by
    change 0 < d.re; have h : 1 / 2 < d.re := hdp; linarith)
  have hlin : 2 * d - 1 ≠ 0 := by
    intro he
    have hr : 2 * modelExponent s.val - 1 = 0 := by
      simpa [d] using congrArg Complex.re he
    linarith
  refine ⟨hz0, ?_, ?_⟩
  · rw [hder]
    exact mul_ne_zero (mul_ne_zero hD0 hlin) (((hR s).2 d hdp).1)
  · intro z hz hne
    rw [((hR s).2 z hz).2]
    have hD := waist_factor_ne_zero s.val s.property z (by
      change 0 < z.re; have h : 1 / 2 < z.re := hz; linarith)
    have hN : spectralFactor s.val z ≠ 0 := by
      rw [spectral_factor_eq_poles]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (mirror_pole_ne s.val hd z hz))
    exact mul_ne_zero (mul_ne_zero hD hN) (((hR s).2 z hz).1)

end Slices

section Compatibility
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include G H A Bsrc Wsrc Dsrc F hZ

lemma actual_holomorphic_factor_exists :
    ∃ R : Waist → ℂ → ℂ, ∀ s : Waist,
      AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), R s z ≠ 0 ∧
        Z s z = waistFactor s.val z * spectralFactor s.val z * R s z :=
  actual_holomorphic_factor_exists_of_slices Dsrc.slices F Z hZ

theorem actual_zeta_zero_data :
    ∀ s : Waist, Z s (modelExponent s.val) = 0 ∧
      deriv (Z s) (modelExponent s.val) ≠ 0 ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) → Z s z ≠ 0 :=
  actual_zeta_zero_data_of_slices Dsrc.slices F Z hZ

end Compatibility

end WP.V5.Spectral.ZetaRegularization
