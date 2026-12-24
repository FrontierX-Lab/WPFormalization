import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.CompactCalibration

/-- The actual Euclidean divergence field dual to the compactly weighted
Poincare one-form chi dx/y. No integral or area property is a field. -/
def planeTestField (chi : ℂ → ℝ) (z : ℂ) : ℂ :=
  (-chi z / z.im) • Complex.I

theorem planeTestField_support_subset (chi : ℂ → ℝ) :
    Function.support (planeTestField chi) ⊆ Function.support chi := by
  intro z hz
  contrapose! hz
  simp only [Function.mem_support, ne_eq, not_not] at hz ⊢
  simp [planeTestField, hz]

theorem planeTestField_hasCompactSupport {chi : ℂ → ℝ}
    (hc : HasCompactSupport chi) : HasCompactSupport (planeTestField chi) :=
  hc.mono (planeTestField_support_subset chi)

theorem planeTestField_norm (chi : ℂ → ℝ) (z : ℂ) :
    ‖planeTestField chi z‖ = |chi z| / |z.im| := by
  simp [planeTestField, Real.norm_eq_abs]

theorem planeTestField_contDiff {chi : ℂ → ℝ} (hc : ContDiff ℝ 1 chi)
    (hs : tsupport chi ⊆ {z : ℂ | 0 < z.im}) :
    ContDiff ℝ 1 (planeTestField chi) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.im = 0
  · have hn : z ∉ tsupport chi := by
      intro h
      have hp := hs h
      change 0 < z.im at hp
      rw [hz] at hp
      exact (lt_irrefl 0) hp
    have he : chi =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
    have hzero : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℂ)) z := contDiffAt_const
    apply hzero.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    simp [planeTestField, hw]
  · exact ((hc.contDiffAt.neg.div Complex.imCLM.contDiff.contDiffAt hz).smul
      contDiffAt_const)

/-- The actual coordinate divergence, with no unspecified sign or density. -/
theorem planeTestField_divergence {chi : ℂ → ℝ} (hc : ContDiff ℝ 1 chi)
    (hs : tsupport chi ⊆ {z : ℂ | 0 < z.im}) (z : ℂ) :
    (fderiv ℝ (planeTestField chi) z 1).re +
      (fderiv ℝ (planeTestField chi) z Complex.I).im =
      chi z / z.im^2 - fderiv ℝ chi z Complex.I / z.im := by
  by_cases hz : z.im = 0
  · have hn : z ∉ tsupport chi := by
      intro h
      have hp := hs h
      change 0 < z.im at hp
      rw [hz] at hp
      exact (lt_irrefl 0) hp
    have hnf : z ∉ tsupport (planeTestField chi) :=
      fun h => hn ((closure_mono (planeTestField_support_subset chi)) h)
    rw [(HasFDerivAt.of_notMem_tsupport ℝ hnf).fderiv]
    simp [hz]
  · have hi := (hasDerivAt_inv hz).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
    have h := ((hc.differentiable (by simp) z).hasFDerivAt.neg.mul hi).smul_const Complex.I
    change HasFDerivAt (planeTestField chi) _ z at h
    rw [h.fderiv]
    simp only [Pi.neg_apply, Function.comp_apply, ContinuousLinearMap.smulRight_apply, add_apply,
      neg_apply, smul_apply, Complex.imCLM_apply,
      Complex.one_im, Complex.I_im, smul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    field_simp [hz]
    ring

end WP.V5.Stage1.CompactCalibration
