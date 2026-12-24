import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainFilling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChart

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable (hr : 2 < 2 * g + n) {C D : Physical.Object g n}
  [Smooth C.prestable.projection] [Smooth D.prestable.projection]

open Physical.Holonomy.Goldman.Periods.Filling

open ComplexEtale.Forget ComplexEtale.Forget.Fibre

variable {g' n' : ℕ} {hr' : 2 < 2 * g' + n'} {Z : Physical.Object g' n'}
  [Smooth Z.prestable.projection]

omit [Smooth C.prestable.projection] in
theorem plot_param (A : Disk C.prestable.projection) {z : ℂ} (hz : z ∈ ball (0 : ℂ) A.r) :
    Brody.Plot (fun w => (parametrization hr A w).point) z := by
  have ha := A.A.analytic _ (A.inside _ (ball_subset_closedBall hz))
  refine ⟨_,A.affine,A.j,A.localPoint,?_,?_⟩
  · have hc : AnalyticAt ℂ A.coord z := A.coord_analytic
    filter_upwards [hc.continuousAt.eventually ha,hc.eventually_analyticAt] with w hw hw' s
    exact (hw s).comp hw'
  filter_upwards [isOpen_ball.eventually_mem hz] with w hw
  exact (param_point hr A hw).symm

theorem disk_test (f : punctured hr C → Surface hr' Z)
    (h : ∀ a : ℂ → punctured hr C, ∀ z,
      Brody.Plot (fun w => (a w).val.point) z → Brody.Plot (fun w => (f (a w)).point) z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f := by
  classical
  intro x
  let A := (covered hr C x.val).choose
  have ha : A.inner x.val.point := (covered hr C x.val).choose_spec
  let c := diskChart hr C A
  have hx : x.val ∈ c.source := ha
  let a := fun z => if h : c.symm z ∈ punctured hr C then
    (⟨c.symm z,h⟩ : punctured hr C) else x
  have he : ∀ᶠ z in 𝓝 (c x), (a z).val = c.symm z := by
    have hp : c.symm (c x) ∈ punctured hr C := (c.left_inv hx).symm ▸ x.property
    filter_upwards [(c.continuousAt_symm (c.map_source hx)).eventually
      ((punctured hr C).isOpen.eventually_mem hp)] with z hz
    change c.symm z ∈ punctured hr C at hz
    rw [show a z = ⟨c.symm z,hz⟩ from dite_eq_left hz]
  have hg : Brody.Plot (fun w => (a w).val.point) (c x) := by
    obtain ⟨T,hT,j,b,hb,hj⟩ := plot_param hr A (coordinate_spec hr A ha).1
    refine ⟨T,hT,j,b,hb,?_⟩
    filter_upwards [he,hj] with w hw hw'
    rw [hw]
    exact hw'
  have hh := plot_smooth hr' Z (f ∘ a) (h a (c x) hg)
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y : punctured hr C => c y) x :=
    (contMDiffAt_subtype_iff (U := punctured hr C) (f := c) (x := x)).mpr
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x.val) hx)
  apply (hh.comp x hc).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually he,continuous_subtype_val.continuousAt.eventually
    (c.open_source.eventually_mem hx)] with y hy hy'
  exact congrArg f (Subtype.ext (hy.trans (c.left_inv hy')).symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
