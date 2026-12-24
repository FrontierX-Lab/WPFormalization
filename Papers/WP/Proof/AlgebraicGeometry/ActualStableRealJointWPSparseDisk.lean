import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparseCover

/-! An embedded ordinary disk separates the sheets of a nearby hyperbolic ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

theorem sparse_disk {d : ℝ} (hd : 0 < d) (F : ℂ → FilledPoint Γ)
    (hc : ∀ z ∈ closedBall (0 : ℂ) d, ContinuousAt F z)
    (hi : InjOn F (closedBall (0 : ℂ) d))
    (ho : ∀ z ∈ closedBall (0 : ℂ) d, F z ∈ range (oldPoint Γ))
    {x y : ℍ} {r : ℝ} (hy : y ∈ ball x r) (he : π₀ x = π₀ y)
    (ha : ∀ z ∈ ball x r, oldPoint Γ (π₀ z) ∈ F '' closedBall (0 : ℂ) d) :
    x = y := by
  let D := closedBall (0 : ℂ) d
  let _ : Nonempty D := ⟨⟨0,mem_closedBall_self hd.le⟩⟩
  let _ := (convex_closedBall (0 : ℂ) d).contractibleSpace ⟨0,mem_closedBall_self hd.le⟩
  let _ : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) d).locallyPathConnectedSpace
  let W := (oldInclusionPartial Γ).symm ∘ F
  have hw : ContinuousOn W D := by
    intro z hz
    obtain ⟨p, hp⟩ := ho z hz
    exact ((unfill_analytic Γ p).continuousAt.comp_of_eq (hc z hz) hp.symm).continuousWithinAt
  have hW : ∀ z : D, oldPoint Γ (W z) = F z := by
    intro z
    obtain ⟨p, hp⟩ := ho z z.property
    simp only [W, Function.comp_apply, ← hp, oldPartial_symm_oldPoint]
  apply sparse_cover Γ (D.domRestrict W) (continuousOn_iff_continuous_domRestrict.mp hw) _ hy he
  · intro z hz
    obtain ⟨v,hv,he⟩ := ha z hz
    exact ⟨⟨v,hv⟩,show W v = π₀ z by
      simp only [W,Function.comp_apply,he,oldPartial_symm_oldPoint]⟩
  intro v u h
  refine Subtype.ext (hi v.property u.property ?_)
  rw [← hW v,← hW u,show W v = W u from h]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
