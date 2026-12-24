import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizablePlane

/-! One lift of a compact embedded disk over a hyperbolic ball. -/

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

theorem sparse_cover {D : Type} [TopologicalSpace D] [CompactSpace D]
    [ContractibleSpace D] [LocallyPathConnectedSpace D] [Nonempty D]
    (K : D → OrbitSurface Γ) (hc : Continuous K) (hi : Function.Injective K)
    {x y : ℍ} {r : ℝ} (hy : y ∈ ball x r) (he : π₀ x = π₀ y)
    (ha : ∀ z ∈ ball x r, π₀ z ∈ range K) : x = y := by
  classical
  have hx := mem_ball_self (pos_of_mem_ball hy) (x := x)
  have hπ := OrbitSurface.projection_isCoveringMap Γ
  let B : ℍ → D := Function.invFun K ∘ π₀
  have hs : EqOn (K ∘ B) (π₀) (ball x r) :=
    fun z hz => Function.invFun_eq (ha z hz)
  have hb : ContinuousOn B (ball x r) :=
    (hc.isClosedEmbedding hi).isInducing.continuousOn_iff.mpr
      (hπ.continuous.continuousOn.congr hs)
  obtain ⟨L, ⟨hl, hL⟩, _⟩ := hπ.existsUnique_continuousMap_lifts ⟨K,hc⟩ (B x) x (hs hx).symm
  have hp : IsPreconnected (ball x r) := by
    rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image,
      UpperHalfPlane.image_coe_ball]
    exact (convex_ball _ _).isPreconnected
  have h : EqOn (L ∘ B) id (ball x r) := hπ.eqOn_of_comp_eqOn hp
    (L.continuous.comp_continuousOn hb) continuousOn_id
    (fun z hz => (congrFun hL (B z)).trans (hs hz)) hx hl
  have hxy : B x = B y := congrArg (Function.invFun K) he
  exact (h hx).symm.trans ((congrArg L hxy).trans (h hy))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
