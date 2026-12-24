import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalAffine

/-! Each polynomial chart is analytic in the complex disk atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


theorem loc_analytic (b : Bool) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (loc hr C b) := by
  intro x
  let y := loc hr C b x
  let D := (covered hr C y).choose
  have hy : D.inner y.point := (covered hr C y).choose_spec
  let u := coordinate hr D y
  have h₀ : u ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hy).1
  have h₁ : ev x ≫ chart hr C b = D.localPoint u ≫ D.j ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (coordinate_spec hr D hy).2.symm
  obtain ⟨V, hV, l, r, w, hl, hw, hw'⟩ := Position.immersed_lift (chart hr C b) (𝟙 _) D.j
    (ev_analytic (Position.axis.symm x))
    (Eventually.of_forall fun z => ⟨_, (Category.comp_id _).symm⟩)
    (D.localPoint u) h₁
  rw [Category.comp_id] at hl
  let a := fun z => w z ≫ r
  have ha : AnalyticPoints a (Position.axis.symm x) := hw.comp r
  have hu : ∀ᶠ z in 𝓝 (Position.axis.symm x), ev (z 0) ≫ chart hr C b = a z ≫ D.j := by
    filter_upwards [hw'] with z hz
    rw [← hz, Category.assoc, hl, ← Category.assoc]
  have hh : a (Position.axis.symm x) = D.localPoint u := by
    apply (cancel_mono D.j).mp
    exact hu.self_of_nhds.symm.trans (coordinate_spec hr D hy).2.symm
  have hg : ∀ᶠ z in 𝓝 (Position.axis.symm x),
      a z ≫ D.j ≫ C.prestable.projection = 𝟙 _ := by
    filter_upwards [hu] with z hz
    rw [← Category.assoc, ← hz, Category.assoc, chart_ground, ev_ground]
  have hd := D.inside _ (ball_subset_closedBall h₀)
  have h := D.A.recovers ha hg hd hh
  let f := fun z => Position.axis (D.A.read (a (Position.axis.symm z))) - D.c
  have hf : AnalyticAt ℂ f x :=
    ((Position.axis.analyticAt _).comp
      ((D.A.read_analytic ha).comp (Position.axis.symm.analyticAt _))).sub analyticAt_const
  have hf₀ : f x = u := by
    change Position.axis (D.A.read (a (Position.axis.symm x))) - D.c = _
    rw [hh, Disk.localPoint, D.A.read_point hd]
    exact add_sub_cancel_left _ _
  have hf' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x := contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt
  have ht : f x ∈ ball (0 : ℂ) D.r := hf₀.symm ▸ h₀
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (parametrization hr D) (f x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) ht
  apply (hp.comp x hf').congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (isOpen_ball.eventually_mem ht),
    Position.axis.symm.continuous.continuousAt.eventually (hu.and h)] with z hz hz'
  have e : D.coord (f z) = D.A.read (a (Position.axis.symm z)) := by
    funext i
    rw [Subsingleton.elim i 0]
    exact add_sub_cancel _ _
  apply Surface.ext
  rw [Function.comp_apply, param_point hr D hz]
  exact hz'.1.trans (congrArg (· ≫ D.j) (hz'.2.2.trans (congrArg D.A.point e.symm)))

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
