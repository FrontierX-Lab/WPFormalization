import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyCircle

/-! One centered rotation controls point samples and the joint developing germ. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


open Beltrami

def diskSpin (f : ℂ → ℂ) : SL₂ := circleFrame (Complex.exp (Complex.log (Beltrami.phase f) / 2))

theorem disk_spin_apply {f : ℂ → ℂ} {ν : Coeff} {r : ℝ} (h : diskSolution f ν r) (w : ℍ) :
    cayley (diskSpin f • w) = Beltrami.phase f * cayley w := by
  have hu := phase_unit h
  have hn : Beltrami.phase f ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  let t := Complex.exp (Complex.log (Beltrami.phase f) / 2)
  have he : t ^ 2 = Beltrami.phase f := by
    rw [show t = Complex.exp _ from rfl, sq, ← Complex.exp_add, add_halves, Complex.exp_log hn]
  have ht : ‖t‖ = 1 := by
    rw [← he, norm_pow] at hu
    nlinarith [norm_nonneg t]
  exact (circle_phase ht w).trans (congrArg (· * cayley w) he)

variable {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem phase_sample (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r)
    {w : ℂ} (hw : ‖w‖ < 1)
    (hg : ∀ᶠ v in 𝓝 (x, w), DifferentiableAt ℂ (H v.1) v.2) :
    ContDiffAt ℝ 1 (fun y => Beltrami.phase (H y) * H y w) x := by
  have hh : ∀ᶠ v in 𝓝 (x, (0 : ℂ)), DifferentiableAt ℂ (H v.1) v.2 := by
    filter_upwards [continuousAt_fst.eventually h,
      continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) hr)] with v hv hv'
    exact hv.2.2.2.1 v.2 hv'
  have hd := scaled_difference hμ h₀ hr hs h (by norm_num : ‖(0 : ℂ)‖ < 1) hw hh hg
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x (scale_smooth hμ h₀ hr hs h)
  have hn : (↑‖Beltrami.scale (H x)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (scale_ne h.self_of_nhds))
  apply (((hc.inv hn).mul hd.contDiffAt).of_le (by simp)).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  simp only [Pi.inv_apply, Function.comp_apply, Complex.ofRealCLM_apply, hy.2.1, sub_zero,
    Beltrami.phase, mul_assoc]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
