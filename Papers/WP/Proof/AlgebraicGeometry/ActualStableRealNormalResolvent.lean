import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalGrouping

/-! Physical length data for the two disjoint kinds of McShane terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut
open scoped ENNReal

structure Resolution (x : ℝ) (y : BoundaryWall U → ℝ) where
  R : exits hG o ho i x → Bool → representatives hG o ho i x
  injective : Function.Injective (bundled hG o ho i R)
  incidences : ∀ j b, incident hG o ho i j b (R j b)
  P : exits hG o ho i x → SL(2, ℝ)
  signed : ∀ j, same (link o ho i j.val.val.val) (P j)
  signs : ∀ j, aligned (P j)
  external : ∀ j, neighbors (peripheral (P j) (y j.val.val.val)) x
  width : ∀ j, volume (gap hG o ho i j.val.val) + volume (gap hG o ho i (R j true).val) +
    volume (gap hG o ho i (R j false).val) =
      ENNReal.ofReal (fourMarkedBoundaryGap x (y j.val.val.val)
        (traceLength (slide (peripheral (P j) (y j.val.val.val)) (-x))))
  B : residual hG o ho i R → SL(2, ℝ)
  internal : ∀ j, generator hG o ho i j.val (B j)

include hc hv hb hx in
theorem resolve (hN : nonpants G o ho i x)
    (y : BoundaryWall U → ℝ) (hy : ∀ j, period o ho j G (y j)) :
    Nonempty (Resolution hG o ho i x y) := by
  choose P R hs ha he hr hw using fun j : exits hG o ho i x =>
    exterior_bundle hG o ho i hc hv hb hx j (hy j.val.val.val)
  have hi := bundled_injective hG o ho i hc hv hb hx hN (fun j => ⟨_, hy j⟩) R hr
  have hB (j : residual hG o ho i R) : ∃ A, generator hG o ho i j.val A := by
    have hh : incoming hG i j.val.val.val := by
      by_contra h
      exact j.property ⟨(⟨j.val, h⟩, none), rfl⟩
    obtain ⟨g, hg⟩ := hh
    have hn : i ≠ move hG g i := by rw [hg]; exact awake.ne hG o ho i j.val.val
    obtain ⟨k, A, hk, ha, hA⟩ := neighboring_matrix hG o ho i hc hv hb hx g hn
    exact ⟨A, hA, k, hk.trans hg, ha⟩
  choose B hb' using hB
  exact ⟨⟨R, hi, hr, P, hs, ha, he, hw, B, hb'⟩⟩

end WP.Geometry.HyperbolicGaps.Normal
