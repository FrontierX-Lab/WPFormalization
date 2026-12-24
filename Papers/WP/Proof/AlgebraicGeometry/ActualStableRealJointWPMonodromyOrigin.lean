import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromyPhase

/-! Recover the smooth Iwasawa section and its motion at the origin from one disk point. -/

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


theorem point_entries {p : E → ℍ} (h : ContDiffAt ℝ 1 (fun y => cayley (p y)) x) :
    Entries (fun y => (p y).toSL2R) x := by
  have hc : ContDiffAt ℝ 1 (fun y => (p y : ℂ)) x := by
    let t := fun y => cayley (p y)
    have hn := one_sub_ne_zero_of_norm_lt_one _ (cayley_norm_lt_one (p x))
    have he : (fun y => (p y : ℂ)) = fun y => inverseCayley (t y) := by
      funext y
      change _ = (cayleyHomeomorph.symm (cayleyHomeomorph (p y)) : ℂ)
      rw [cayleyHomeomorph.symm_apply_apply]
    rw [he]
    unfold inverseCayley
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (contDiffAt_const.add h)).mul
      ((contDiffAt_const.sub h).inv hn)
  have hr := Complex.reCLM.contDiff.contDiffAt.comp x hc
  have hi := Complex.imCLM.contDiff.contDiffAt.comp x hc
  have hs := hi.sqrt (p x).im_pos.ne'
  have hn := (Real.sqrt_pos.mpr (p x).im_pos).ne'
  intro i j
  fin_cases i <;> fin_cases j
  · exact hs
  · exact hr.div hs hn
  · exact contDiffAt_const
  · exact contDiffAt_const.div hs hn

theorem entries_origin {A : E → SL₂} (h : Entries A x) :
    ContDiffAt ℝ 1 (fun y => cayley (A y • i₀)) x := by
  have hc (i j) : ContDiffAt ℝ 1 (fun y => (A y i j : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (h i j)
  have ha : ContDiffAt ℝ 1 (fun y => (↑(A y • i₀) : ℂ)) x := by
    simp_rw [UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_mul_inv]
    exact (((hc 0 0).mul contDiffAt_const).add (hc 0 1)).mul
      ((((hc 1 0).mul contDiffAt_const).add (hc 1 1)).inv
        (by exact UpperHalfPlane.denom_ne_zero (A x) i₀))
  unfold cayley
  simp only [div_eq_mul_inv]
  exact (ha.sub contDiffAt_const).mul ((ha.add contDiffAt_const).inv
    (by exact cayley_denominator_ne_zero (A x • i₀)))

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
