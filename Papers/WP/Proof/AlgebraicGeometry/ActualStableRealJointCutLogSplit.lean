import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryLogDepth

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge






open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

variable {f : Model d → ℂ} {w : RealModel d → ℝ}


theorem depth_split (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x)
    (he : ρ =ᶠ[𝓝 x] squareWeight f w) (hu : ρ x ≤ 1) (u : E) :
    dir u (logDepth f) x = dir u (fun z => Real.log (w z)) x -
      scale (ρ x) * normal ρ x u := by
  have hh : logDepth f =ᶠ[𝓝 x] (fun y => Real.log (w y)) +
      (fun y => 1 - Real.log (ρ y)) := by
    filter_upwards [(hf.continuousAt.comp (complexify d).continuousAt).eventually_ne hz,
      hw.continuousAt.eventually_ne hp.ne',he] with y hy hy' h
    change f (c y) ≠ 0 at hy
    simp only [Pi.add_apply,h,squareWeight,logDepth,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)) hy']
    ring
  obtain ⟨ha,hb⟩ := depth_regular hf hz hw hp
  have hd := (ha.differentiableAt (by simp)).congr_of_eventuallyEq he
  have hr : 0 < ρ x := he.self_of_nhds.symm ▸ hb
  have hs := scale_pos hr hu
  let H := ((hw.differentiableAt (by simp)).hasFDerivAt.log hp.ne').add
    ((hd.hasFDerivAt.log hr.ne').const_sub 1)
  rw [dir,hh.fderiv_eq,H.fderiv,dir,((hw.differentiableAt (by simp)).hasFDerivAt.log hp.ne').fderiv]
  simp only [normal,_root_.add_apply,_root_.neg_apply,_root_.smul_apply,smul_eq_mul]
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
