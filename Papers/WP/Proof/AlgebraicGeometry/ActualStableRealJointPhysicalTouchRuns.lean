import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendInterior

/-! A positive turn through an exposed adjacent wall runs along one of the two boundary words. -/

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


namespace OrderTrace

include hc hv hb hx in
theorem touch_runs {a b : G} (ha : same (matrix o ho i a) (diagonal (-x)))
    (hf : move hG a⁻¹ i = i) (hs : 0 < turn a.val b.val)
    (h : Touch hG o ho i (move hG b i)) :
    ∃ j : BoundaryWall U, Runs o ho j b ∨ Runs o ho j (b * a) := by
  obtain ⟨j,hj,g,hg,he⟩ := h
  obtain ⟨y,hy,hg'⟩ := hg
  have hg : Runs o ho j.val g := ⟨y,hy,hg'⟩
  obtain ⟨P,hp,_,_,_,hR,_,_⟩ := triplet hG o ho i hc hv hb hx j hj hy
  obtain ⟨k,_,hk,hu⟩ := frame_period hG o ho i hp hy
  have hr : Runs o ho j.val k := ⟨y,hy,Or.inr hu⟩
  refine ⟨j.val,?_⟩
  rcases runs_equal hg hr with ht|ht
  · rw [ht] at he
    exact Or.inl ((switch_unique hG o ho i hx hR.1 ha hk he hs) ▸ hr)
  have hm : same (matrix o ho i (k⁻¹ * a⁻¹)) (opposite (peripheral P y) x) := by
    have h' := ha.inv
    rw [diagonal_inv,neg_neg] at h'
    rw [matrix_mul,← matrix_inv,← matrix_inv]
    exact hk.backed.mul h'
  have hh : move hG (k⁻¹ * a⁻¹) i = move hG b i := by rw [move_mul,hf,← ht,he]
  have h' := switch_unique hG o ho i hx (opposite_neighbors hR.1) ha hm hh hs
  right
  rw [← h',inv_mul_cancel_right]
  exact runs_inv _ _ _ hr

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
