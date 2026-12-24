import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSeparate

/-! Transport the exact seam relation along the primitive stabilizer. -/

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

def carry {u : G} (hu : move hG u i = i) {a : ℝ}
    (he : same (matrix o ho i u) (diagonal a)) (j : awake hG o ho i) : awake hG o ho i :=
  ⟨move hG u j.val, _, shift_first hG o ho i he hu _ _ j.property.choose_spec⟩

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem carry_gap {u : G} (hu : move hG u i = i) {a : ℝ}
    (he : same (matrix o ho i u) (diagonal a)) (j : awake hG o ho i) :
    gap hG o ho i (carry hG o ho i hu he j) = (fun s => s + a) '' gap hG o ho i j :=
  shift_region hG o ho i he hu _

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem carry_volume {u : G} (hu : move hG u i = i) {a : ℝ}
    (he : same (matrix o ho i u) (diagonal a)) (j : awake hG o ho i) :
    volume (gap hG o ho i (carry hG o ho i hu he j)) = volume (gap hG o ho i j) := by
  rw [carry_gap]
  have h : (fun s => s + a) '' gap hG o ho i j =
      (fun s => s + -a) ⁻¹' gap hG o ho i j := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa only [mem_preimage, add_neg_cancel_right] using hs
    intro ht
    exact ⟨_, ht, neg_add_cancel_right _ _⟩
  rw [h, measure_preimage_add_right]

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem carry_follows {u : G} (hu : move hG u i = i) {a : ℝ}
    (he : same (matrix o ho i u) (diagonal a)) {j k : awake hG o ho i}
    (h : follows hG o ho i j k) :
    follows hG o ho i (carry hG o ho i hu he j) (carry hG o ho i hu he k) := by
  obtain ⟨p, q, b, hp, hq⟩ := h
  refine ⟨p + a, q + a, b + a, ?_, ?_⟩
  · rw [carry_gap, hp, image_add_const_Ioo]
  rw [carry_gap, hq, image_add_const_Ioo]

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem move_incoming (u : G) (j : BoundaryWall U) :
    incoming hG i (move hG u j) ↔ incoming hG i j := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨u⁻¹ * v, by rw [move_mul, hv, move_inv]⟩
  rintro ⟨v, hv⟩
  exact ⟨u * v, by rw [move_mul, hv]⟩

end WP.Geometry.HyperbolicGaps.Normal
