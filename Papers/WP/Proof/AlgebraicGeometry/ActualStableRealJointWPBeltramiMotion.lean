import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiBound

/-! The local Beltrami equation and invariance under a holomorphic change of target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


variable {G φ H : ℂ → ℂ} {z t m : ℂ}

def shift (G φ : ℂ → ℂ) (t : ℂ) (w : ℂ) : ℂ := G w + t * φ (G w)

theorem shift_derivatives (hg : DifferentiableAt ℂ G z)
    (hφ : DifferentiableAt ℝ φ (G z)) (t : ℂ) :
    dz (shift G φ t) z = dz G z + t * dz (φ ∘ G) z ∧
    dbar (shift G φ t) z = t * dbar (φ ∘ G) z := by
  have hp := hφ.comp z (hg.restrictScalars ℝ)
  have he : fderiv ℝ (shift G φ t) z =
      fderiv ℝ G z + t • fderiv ℝ (φ ∘ G) z := by
    exact (fderiv_fun_add (hg.restrictScalars ℝ) (hp.const_mul t)).trans
      (congrArg (fun a => fderiv ℝ G z + a) (fderiv_const_mul hp t))
  have hh := (plane_holomorphic hg).2
  unfold dbar at hh
  simp only [dz, dbar, he, add_apply, smul_apply,
    smul_eq_mul]
  constructor
  · ring
  · linear_combination hh

theorem shift_equation (hg : DifferentiableAt ℂ G z) (hgn : deriv G z ≠ 0)
    (hφ : DifferentiableAt ℝ φ (G z))
    (hm : m * (1 + t * (dz (φ ∘ G) z / dz G z)) = t * (dbar (φ ∘ G) z / dz G z)) :
    dbar (shift G φ t) z = m * dz (shift G φ t) z := by
  have hn : dz G z ≠ 0 := by
    rw [(plane_holomorphic hg).1]
    exact mul_ne_zero two_ne_zero hgn
  rw [(shift_derivatives hg hφ t).1, (shift_derivatives hg hφ t).2]
  field_simp at hm
  linear_combination -hm

theorem postcompose {B : ℂ → ℂ} (hg : DifferentiableAt ℝ G z)
    (hb : DifferentiableAt ℂ B (G z)) (he : H =ᶠ[𝓝 z] B ∘ G)
    (hm : dbar G z = m * dz G z) : dbar H z = m * dz H z := by
  have h : fderiv ℝ H z = deriv B (G z) • fderiv ℝ G z :=
    he.fderiv_eq.trans (hb.hasDerivAt.comp_hasFDerivAt z hg.hasFDerivAt).fderiv
  unfold dbar dz at hm
  simp only [dbar, dz, h, smul_apply, smul_eq_mul]
  linear_combination deriv B (G z) * hm

end WP.Analysis.PlanarRegularity.Beltrami
