import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShared

/-! Linear order of other boundary walls as seen from the distinguished cuff. -/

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


def beforeWall (k j : BoundaryWall U) : Prop :=
  ∀ a ∈ shadow o ho i k, ∀ b ∈ shadow o ho i j, a < b

variable (hc : IsClosed U) (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)

include hc hv hb in
theorem before_test {k j : BoundaryWall U} (hne : k ≠ j)
    {a s : ℝ} (ha : a ∈ shadow o ho i k) (hs : s ∈ shadow o ho i j) :
    beforeWall o ho i k j ↔ a < s := by
  refine ⟨fun h => h _ ha _ hs,?_⟩
  intro has u hu v hv'
  have hk : i ≠ k := by rintro rfl; rw [shadow_self] at ha; exact ha
  have hj : i ≠ j := by rintro rfl; rw [shadow_self] at hs; exact hs
  have hd := Set.disjoint_left.mp (shadow_disjoint o ho i hc hv hb hne)
  have hu' : u < s := by
    by_contra! h
    exact hd ((shadow_interval o ho i hc hv hb k hk).Icc_subset ha hu ⟨has.le,h⟩) hs
  by_contra! h
  exact hd hu ((shadow_interval o ho i hc hv hb j hj).Icc_subset hv' hs ⟨h,hu'.le⟩)

include hc hv hb in
theorem wall_coordinates {k : BoundaryWall U} (hk : i ≠ k) {z : ℍ} (hz : z ∈ k.val) :
    ∃ a, a ∈ shadow o ho i k ∧ ∃ t, ray o ho i a t = z := by
  obtain ⟨a,t,ht,h⟩ := ray_covers o ho i hv _ (hc.frontier_subset (k.property.choose_spec.2 hz))
  exact ⟨a, (wall_region o ho i k hc hv hb hk a).mp ⟨t,ht,by rwa [h]⟩, t, h⟩

include hc hv hb in
theorem before_side {k j : BoundaryWall U} (hk : i ≠ k) (hne : k ≠ j)
    {z : ℍ} (hz : z ∈ k.val) {s : ℝ} (hs : s ∈ shadow o ho i j) :
    (beforeWall o ho i k j ↔ sideValue o ho i s z < 0) ∧ sideValue o ho i s z ≠ 0 := by
  obtain ⟨a,ha,t,rfl⟩ := wall_coordinates o ho i hc hv hb hk hz
  have he : a ≠ s := by
    rintro rfl
    exact Set.disjoint_left.mp (shadow_disjoint o ho i hc hv hb hne) ha hs
  rw [before_test o ho i hc hv hb hne ha hs, side_ray, sub_neg,
    sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_lt_exp]
  exact ⟨Iff.rfl, sub_ne_zero.mpr (mt
    (sq_eq_sq₀ (Real.exp_pos a).le (Real.exp_pos s).le).mp (Real.exp_injective.ne he))⟩

include hc hv hb in
theorem same_side {k l j : BoundaryWall U} (hk : i ≠ k) (hl : i ≠ l)
    (hkj : k ≠ j) (hlj : l ≠ j) {z w : ℍ} (hz : z ∈ k.val) (hw : w ∈ l.val)
    {s : ℝ} (hs : s ∈ shadow o ho i j) :
    (beforeWall o ho i k j ↔ beforeWall o ho i l j) ↔
      0 < sideValue o ho i s z * sideValue o ho i s w := by
  obtain ⟨a,b⟩ := before_side o ho i hc hv hb hk hkj hz hs
  obtain ⟨c,d⟩ := before_side o ho i hc hv hb hl hlj hw hs
  rw [a,c,mul_pos_iff]
  grind

end WP.Geometry.HyperbolicGaps.Normal
