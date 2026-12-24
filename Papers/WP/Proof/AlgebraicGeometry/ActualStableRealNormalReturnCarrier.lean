import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSameShoreCornerCarrier
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCentralArc

/-! The open segment of the returning ray avoids every projected boundary. -/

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
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G
local notation "P" => wallFrame U o ho i
local notation "R" => ray o ho i

theorem ray_zero (s : ℝ) : R s 0 = conjugateAxis P s := by
  rw [ray,show fermiPoint 0 s = axis s by
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,axis]]
  rfl

theorem starts_inside (s t : ℝ) (ht : 0 < t) :
    0 < ((P)⁻¹ • R s t).re := by
  rw [ray,inv_smul_smul]
  exact div_pos (mul_pos (Real.exp_pos s) (Real.sinh_pos_iff.mpr ht)) (Real.cosh_pos _)

include hc hv hb in
omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem avoids_walls {s T : ℝ} (hT : R s T ∈ U) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (j : BoundaryWall U) : R s t ∉ j.val := by
  intro h
  by_cases h' : i = j
  · subst j
    have h₀ := (path_zero_iff o ho i i s t).mp h
    rw [mul_smul] at h₀
    exact (starts_inside o ho i s t ht.1).ne' h₀
  have he := passes _ s t T (path_starts o ho i j hc hv hb h' s)
    ((path_zero_iff o ho i j s t).mp h) ht.1.le ht.2
  rw [mul_smul] at he
  exact he.not_ge (wall_inside_nonneg U hv o ho j _ hT)

include hG hc hv hb in
omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem strict_frame {s T : ℝ} (hT : R s T ∈ U) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (g : G) : 0 < (((g : SL(2, ℝ))*P)⁻¹ • R s t).re := by
  have htU : R s t ∈ U :=
    hv (R s) (ray_isometry o ho i s) 0 T
      (hc.frontier_subset (i.property.choose_spec.2 (ray_begin o ho i s))) hT t
      (by rw [uIcc_of_le (ht.1.trans ht.2).le]; exact ⟨ht.1.le,ht.2.le⟩)
  rw [mul_inv_rev,mul_smul]
  refine lt_of_le_of_ne (wall_inside_nonneg U hv o ho i _ (hG g⁻¹ _ htU)) ?_
  intro he
  apply avoids_walls o ho i hc hv hb hT ht (move hG g i)
  refine ⟨(g : SL(2, ℝ))⁻¹ • R s t,?_,smul_inv_smul _ _⟩
  rw [←(wallFrame_spec U o ho i).1,frame_axis_iff]
  exact he.symm

end WP.Geometry.HyperbolicGaps.Normal
