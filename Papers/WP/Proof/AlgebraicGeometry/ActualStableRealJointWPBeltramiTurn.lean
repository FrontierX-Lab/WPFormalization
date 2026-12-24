import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDouble

/-! Reflection of a Beltrami differential by the real chain rule. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

theorem turn_smooth {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ 1 turn z :=
  conjCLE.contDiff.contDiffAt.inv ((map_ne_zero conj).mpr h)

theorem turn_derivative {z : ℂ} (h : z ≠ 0) (v : ℂ) :
    fderiv ℝ turn z v = -((conj z)⁻¹ ^ 2) * conj v := by
  have hn : conjCLE z ≠ 0 := (map_ne_zero conj).mpr h
  change fderiv ℝ (Inv.inv ∘ conjCLE) z v = _
  rw [fderiv_comp _ (differentiableAt_inv hn) conjCLE.differentiableAt, fderiv_inv' hn,
    ContinuousLinearEquiv.fderiv]
  change -((conj z)⁻¹ * conj v * (conj z)⁻¹) = _
  ring

private theorem rotate (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z + I * L (z * -I) = z * (L 1 - I * L I) ∧
    L z - I * L (z * -I) = conj z * (L 1 + I * L I) := by
  have he (w : ℂ) : L w = w.re * L 1 + w.im * L I := by
    have h : w = w.re • (1 : ℂ) + w.im • I := by simp
    have ht := congrArg L h
    rw [map_add, map_smul, map_smul, real_smul, real_smul] at ht
    exact ht
  rw [he z, he (z * -I)]
  simp only [mul_neg, neg_re, neg_im, mul_I_re, mul_I_im, neg_neg, ofReal_neg]
  have h₁ := re_add_im z
  have h₂ := congrArg (conj : ℂ → ℂ) h₁
  simp only [map_add, map_mul, conj_ofReal, conj_I] at h₂
  constructor
  · linear_combination (L 1 - I * L I) * h₁ + ((z.im : ℂ) * L I) * I_sq
  · linear_combination (L 1 + I * L I) * h₂ + ((z.im : ℂ) * L I) * I_sq

theorem turn_equation {H : ℂ → ℂ} {z m : ℂ} (hz : z ≠ 0)
    (hn : H (turn z) ≠ 0) (hd : DifferentiableAt ℝ H (turn z))
    (he : dbar H (turn z) = m * dz H (turn z)) :
    dbar (turn ∘ H ∘ turn) z = (z / conj z) ^ 2 * conj m * dz (turn ∘ H ∘ turn) z := by
  have hs := (turn_smooth hz).differentiableAt one_ne_zero
  let w := -((conj z)⁻¹ ^ 2)
  have h := rotate (fderiv ℝ H (turn z)) w
  have hk : dz (H ∘ turn) z = conj w * dbar H (turn z) ∧
      dbar (H ∘ turn) z = w * dz H (turn z) := by
    simp only [dz, dbar, fderiv_comp z hd hs]
    simp only [ContinuousLinearMap.comp_apply, turn_derivative hz, map_one, mul_one, conj_I]
    exact h.symm
  have hh (v : ℂ) : fderiv ℝ (turn ∘ H ∘ turn) z v =
      -((conj (H (turn z)))⁻¹ ^ 2) * conj (fderiv ℝ (H ∘ turn) z v) := by
    rw [fderiv_comp z (g := turn) (f := H ∘ turn)
      ((turn_smooth hn).differentiableAt one_ne_zero) (hd.comp z hs),
      ContinuousLinearMap.comp_apply, Function.comp_apply, turn_derivative hn]
  have hv : w = (z / conj z) ^ 2 * conj w := by
    have hm : conj z ≠ 0 := (map_ne_zero conj).mpr hz
    simp only [w, map_neg, map_pow, map_inv₀, conj_conj]
    field_simp
  let A := -((conj (H (turn z)))⁻¹ ^ 2)
  have hu : dbar (turn ∘ H ∘ turn) z = A * conj (dz (H ∘ turn) z) ∧
      dz (turn ∘ H ∘ turn) z = A * conj (dbar (H ∘ turn) z) := by
    simp only [A, dz, dbar, hh, map_sub, map_add, map_mul, conj_I]
    constructor <;> ring
  rw [hu.1, hu.2, hk.1, hk.2, he, map_mul, map_mul, map_mul, conj_conj]
  conv_lhs => rw [hv]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
