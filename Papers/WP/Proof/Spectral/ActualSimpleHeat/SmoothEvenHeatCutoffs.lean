import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Genuine smooth even compact length truncations of the original
complex heat kernel; these are admissible inputs to the original simple
L1 theorem, and equal the full heat test on [0,R]. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP.Task2.CoefficientsWindows

def heatCutoff (R : ℝ) (hR : 2 ≤ R) : ContDiffBump (0 : ℝ) :=
  ⟨R, R + 1, by linarith, by linarith⟩

theorem heatCutoff_range (R : ℝ) (hR : 2 ≤ R) (u : ℝ) :
    0 ≤ heatCutoff R hR u ∧ heatCutoff R hR u ≤ 1 :=
  ⟨(heatCutoff R hR).nonneg, (heatCutoff R hR).le_one⟩

theorem heatCutoff_one (R : ℝ) (hR : 2 ≤ R) (u : ℝ) (hu0 : 0 ≤ u) (huR : u ≤ R) :
    heatCutoff R hR u = 1 := by
  apply (heatCutoff R hR).one_of_mem_closedBall
  change u ∈ Metric.closedBall (0 : ℝ) R
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu0] using huR

theorem heatCutoff_zero (R : ℝ) (hR : 2 ≤ R) (u : ℝ) (hu : R + 1 ≤ u) :
    heatCutoff R hR u = 0 := by
  apply (heatCutoff R hR).zero_of_le_dist
  change R + 1 ≤ dist u (0 : ℝ)
  simpa only [dist_zero_right, Real.norm_eq_abs] using hu.trans (le_abs_self u)

theorem geodesicHeatKernel_contDiff_length (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => geodesicHeatKernel z u) := by
  unfold geodesicHeatKernel
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.sub ((hu.pow 2).div_const (4 * z))).cexp.div_const _

theorem geodesicHeatKernel_even_length (z : ℂ) (u : ℝ) :
    geodesicHeatKernel z (-u) = geodesicHeatKernel z u := by
  simp only [geodesicHeatKernel, Complex.ofReal_neg, neg_sq]

def heatCutoffTestRe (R : ℝ) (hR : 2 ≤ R) (z : ℂ) (u : ℝ) : ℝ :=
  heatCutoff R hR u * (geodesicHeatKernel z u).re

def heatCutoffTestIm (R : ℝ) (hR : 2 ≤ R) (z : ℂ) (u : ℝ) : ℝ :=
  heatCutoff R hR u * (geodesicHeatKernel z u).im

theorem heatCutoffTestRe_contDiff (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (heatCutoffTestRe R hR z) :=
  (heatCutoff R hR).contDiff.mul
    (Complex.reCLM.contDiff.comp (geodesicHeatKernel_contDiff_length z))

theorem heatCutoffTestIm_contDiff (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (heatCutoffTestIm R hR z) :=
  (heatCutoff R hR).contDiff.mul
    (Complex.imCLM.contDiff.comp (geodesicHeatKernel_contDiff_length z))

theorem heatCutoffTestRe_compact (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    HasCompactSupport (heatCutoffTestRe R hR z) :=
  (heatCutoff R hR).hasCompactSupport.mul_right

theorem heatCutoffTestIm_compact (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    HasCompactSupport (heatCutoffTestIm R hR z) :=
  (heatCutoff R hR).hasCompactSupport.mul_right

theorem heatCutoffTestRe_even (R : ℝ) (hR : 2 ≤ R) (z : ℂ) (u : ℝ) :
    heatCutoffTestRe R hR z (-u) = heatCutoffTestRe R hR z u := by
  unfold heatCutoffTestRe
  rw [(heatCutoff R hR).neg, geodesicHeatKernel_even_length]

theorem heatCutoffTestIm_even (R : ℝ) (hR : 2 ≤ R) (z : ℂ) (u : ℝ) :
    heatCutoffTestIm R hR z (-u) = heatCutoffTestIm R hR z u := by
  unfold heatCutoffTestIm
  rw [(heatCutoff R hR).neg, geodesicHeatKernel_even_length]

end WP.V5.Stage1.RegularizedHeat.SimpleHeat
