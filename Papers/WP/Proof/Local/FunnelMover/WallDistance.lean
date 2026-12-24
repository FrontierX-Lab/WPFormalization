import Papers.WP.Proof.Local.FunnelConfinement.WallComponent
import Papers.WP.Proof.Geometry.AxisTubeCoordinates

/-! The distance of an exterior point to the actual closed convex core is
its distance to the genuine boundary line of that exterior component. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.FunnelMover

open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.FunnelConfinement

private theorem distance_to_vertical_projection_le (u v : ℍ)
    (hu : u.re ≤ 0) (hv : 0 ≤ v.re) :
    dist u (⟨⟨0, v.im⟩, v.im_pos⟩ : ℍ) ≤ dist u v := by
  let w : ℍ := ⟨⟨0, v.im⟩, v.im_pos⟩
  have hh : Real.cosh (dist u w) ≤ Real.cosh (dist u v) := by
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
    change ((u.re - 0) ^ 2 + u.im ^ 2 + v.im ^ 2) / (2 * u.im * v.im) ≤ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (neg_nonneg.mpr hu) hv, sq_nonneg v.re]
  have h := Real.cosh_le_cosh.mp hh
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h

theorem infDist_eq_wall_of_outside (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (x : ℍ) (hx : x ∈ wallOutside C o ho i) :
    infDist x C = infDist x i.val := by
  let P := wallFrame C o ho i
  have hAxis : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hsub : i.val ⊆ C := fun y hy => hc.frontier_subset (i.property.choose_spec.2 hy)
  have hne : i.val.Nonempty := hAxis ▸ range_nonempty _
  apply le_antisymm (Metric.infDist_le_infDist_of_subset hsub hne)
  apply (Metric.le_infDist ⟨o, interior_subset ho⟩).mpr
  intro y hy
  let u := P⁻¹ • x
  let v := P⁻¹ • y
  let w : ℍ := ⟨⟨0, v.im⟩, v.im_pos⟩
  have hu : u.re ≤ 0 := (show (P⁻¹ • x).re < 0 from hx).le
  have hv : 0 ≤ v.re := le_of_not_gt fun h =>
    Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) h hy
  have hW : P • w ∈ i.val := by
    rw [← hAxis, frame_axis_iff, inv_smul_smul]
    rfl
  have hxw : dist u w = dist x (P • w) := by
    simpa only [u, inv_smul_smul] using (isometry_smul ℍ P⁻¹).dist_eq x (P • w)
  calc
    infDist x i.val ≤ dist x (P • w) := Metric.infDist_le_dist_of_mem hW
    _ = dist u w := hxw.symm
    _ ≤ dist u v := distance_to_vertical_projection_le u v hu hv
    _ = dist x y := (isometry_smul ℍ P⁻¹).dist_eq x y

end WP.V5.Local.FunnelMover
