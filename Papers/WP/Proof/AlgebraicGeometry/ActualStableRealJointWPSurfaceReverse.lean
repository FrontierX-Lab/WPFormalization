import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceVertical

/-! Reflected complex germs lift on the other half-plane orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open Surface.Capping

open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm
open WP.Topology.CanonicalOrientableBoundary LeanEval.Topology.ClassificationOfSurfaces
open scoped ComplexConjugate


open Mirror

theorem reverse_smooth (g : ℍ → ℂ) {z : ℍ}
    (h : ∀ᶠ w in 𝓝 (vertical z), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g w) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (conj ∘ g ∘ vertical) z := by
  let a := g ∘ UpperHalfPlane.ofComplex
  have ha : AnalyticAt ℂ a (vertical z : ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hh : Tendsto UpperHalfPlane.ofComplex (𝓝 (vertical z : ℂ)) (𝓝 (vertical z)) := by
      simpa only [UpperHalfPlane.ofComplex_apply] using
        (UpperHalfPlane.contMDiffAt_ofComplex (n := ∞)
          (vertical z).im_pos).continuousAt.tendsto
    filter_upwards [hh.eventually h,
      (isOpen_lt continuous_const Complex.continuous_im).eventually_mem (vertical z).im_pos]
      with w hw hp
    exact (hw.comp w (UpperHalfPlane.contMDiffAt_ofComplex hp)).contDiffAt.differentiableAt
      (by simp)
  have hb : AnalyticAt ℂ (conj ∘ a ∘ conj) (-(z : ℂ)) := by
    rw [vertical_val, ← star_neg] at ha
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at ha ⊢
    exact (Complex.continuous_conj.continuousAt.eventually ha).mono fun _ h' =>
      differentiableAt_conj_conj_iff.mpr h'
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℍ => -(w : ℂ)) z :=
    (UpperHalfPlane.contMDiff_coe z).neg
  apply ((hb.contDiffAt.contMDiffAt.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)).comp z hg)
    |>.congr_of_eventuallyEq
  refine Eventually.of_forall fun w => ?_
  change conj (g (vertical w)) = conj (g (UpperHalfPlane.ofComplex (conj (-(w : ℂ)))))
  rw [map_neg, ← Complex.star_def, ← vertical_val, UpperHalfPlane.ofComplex_apply]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
