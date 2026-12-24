import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRescale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll

/-! Analytic planes in actual algebraic smooth fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
open Physical.Holonomy.Goldman.Periods.Filling

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

theorem plot_smooth (g : ℂ → Surface hr C) {x : ℂ}
    (hg : Brody.Plot (fun w => (g w).point) x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g x := by
  let y := g x
  let D := (covered hr C y).choose
  have hy : D.inner y.point := (covered hr C y).choose_spec
  let u := coordinate hr D y
  have h₀ : u ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hy).1
  have he : D.localPoint u ≫ D.j = (g x).point := (coordinate_spec hr D hy).2
  obtain ⟨a,ha,h⟩ := hg.lift D.j he
  have hh : a x = D.localPoint u := (cancel_mono D.j).mp (h.self_of_nhds.trans he.symm)
  have hv : ∀ᶠ z in 𝓝 x, a z ≫ D.j ≫ C.prestable.projection = 𝟙 _ := by
    filter_upwards [h] with z hz
    rw [← Category.assoc,hz]
    exact (g z).ground
  have hd := D.inside _ (ball_subset_closedBall h₀)
  have hu := D.A.recovers ha hv hd hh
  let f := fun z => Position.axis (D.A.read (a z)) - D.c
  have hf : AnalyticAt ℂ f x :=
    ((Position.axis.analyticAt _).comp (D.A.read_analytic ha)).sub analyticAt_const
  have hf₀ : f x = u := by
    unfold f
    rw [hh,Disk.localPoint,D.A.read_point hd]
    exact add_sub_cancel_left _ _
  have hf' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x := contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt
  have ht : f x ∈ ball (0 : ℂ) D.r := hf₀.symm ▸ h₀
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (parametrization hr D) (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) ht
  apply (hp.comp x hf').congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (isOpen_ball.eventually_mem ht),h,hu] with z hz hz' hv'
  have e : D.coord (f z) = D.A.read (a z) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact add_sub_cancel _ _
  apply Surface.ext
  rw [Function.comp_apply,param_point hr D hz,← hz',hv'.2,← e]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
