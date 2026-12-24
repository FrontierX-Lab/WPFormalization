import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalAffine

/-! The inverse polynomial coordinate is analytic on its image in the disk atlas. -/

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


def read (b : Bool) : Surface hr C → ℂ := Function.invFun (loc hr C b)

theorem read_loc (b : Bool) (z : ℂ) : read hr C b (loc hr C b z) = z :=
  Function.leftInverse_invFun (loc_injective hr C b) z

theorem read_analytic (b : Bool) (x : ℂ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read hr C b) (loc hr C b x) := by
  let y := loc hr C b x
  let D := (covered hr C y).choose
  have hy : D.inner y.point := (covered hr C y).choose_spec
  let u := coordinate hr D y
  have h₀ : u ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hy).1
  have h₁ : D.A.point (D.coord u) ≫ D.j = ev x ≫ chart hr C b ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (coordinate_spec hr D hy).2
  obtain ⟨V, hV, l, r, w, hl, hw, hw'⟩ := Position.immersed_lift D.j (𝟙 _) (chart hr C b)
    (D.A.analytic _ (D.inside _ (ball_subset_closedBall h₀)))
    (Eventually.of_forall fun z => ⟨_, (Category.comp_id _).symm⟩)
    (ev x) h₁
  rw [Category.comp_id] at hl
  let a := fun z => w z ≫ r
  have ha : AnalyticPoints a (D.coord u) := hw.comp r
  have hu : ∀ᶠ z in 𝓝 u, D.point z = a (D.coord z) ≫ chart hr C b := by
    filter_upwards [D.coord_analytic.continuousAt.eventually hw'] with z hz
    change D.A.point (D.coord z) ≫ D.j = _
    rw [← hz, Category.assoc, hl, ← Category.assoc]
  let f := fun z => value (a (D.coord z))
  have hf : AnalyticAt ℂ f u := (value_analytic ha).comp D.coord_analytic
  have hf' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f u := contMDiffAt_iff_contDiffAt.mpr hf.contDiffAt
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (coordinate hr D) y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hy
  apply (hf'.comp y hp).congr_of_eventuallyEq
  have ho : ∀ᶠ t : Surface hr C in 𝓝 y, D.inner t.point :=
    (diskChart hr C D).open_source.eventually_mem hy
  filter_upwards [ho, hp.continuousAt.eventually hu] with t ht he
  have h : a (D.coord (coordinate hr D t)) ≫ chart hr C b = t.point :=
    he.symm.trans (coordinate_spec hr D ht).2
  have hg : a (D.coord (coordinate hr D t)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = 𝟙 _ := by
    rw [← chart_ground hr C b, ← Category.assoc, h, t.ground]
  have e : loc hr C b (f (coordinate hr D t)) = t := by
    apply Surface.ext
    exact (congrArg (· ≫ chart hr C b) (ev_value _ hg)).trans h
  exact (congrArg (read hr C b) e.symm).trans (read_loc hr C b _)

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
