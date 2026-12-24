import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSmul
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurn

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery

open Weak
variable {d : ℕ}
local notation "V" => RealModel d
variable {x : RealModel d} {μ δ : RealModel d → ℝ}
    {θ : RealModel d → Alt d 1} {H : RealModel d → Alt d 2}

theorem circle_weak (a : ℝ) (hd : ContDiffAt ℝ 1 δ x) (hp : 0 < δ x)
    (hc : (∀ᶠ y in 𝓝 x, a ≤ μ y) ∨ ContDiffAt ℝ 1 μ x ∧ Differentials θ H x) :
    Differentials (circle a μ δ θ) (turn a μ δ θ H) x := by
  rcases hc with h|⟨hm,ht⟩
  · have hs := hd.continuousAt.eventually (lt_mem_nhds hp)
    refine Differentials.zero.congr ?_ ?_
    · filter_upwards [h,hs] with y hy hy'
      rw [circle,(correction_zero hy' hy).1,zero_smul]
      rfl
    · filter_upwards [h,hs] with y hy hy' using turn_zero θ H hy' hy
  have hf : ContDiffAt ℝ 1 (fun y => correction a (δ y) (μ y)) x :=
    hd.mul ((ramp_smooth.of_le (by simp : 1 ≤ ∞)).contDiffAt.comp x
      ((contDiffAt_const.sub hm).div hd hp.ne'))
  refine (ht.smul hf).congr .rfl ?_
  filter_upwards [hd.eventually (by simp),hm.eventually (by simp),
    hd.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy' hy''
  rw [turn,(taper_rule a (hy'.differentiableAt one_ne_zero)
    (hy.differentiableAt one_ne_zero) hy'').fderiv]
  exact add_comm _ _

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
