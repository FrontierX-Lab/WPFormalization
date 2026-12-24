import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Wall

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierWall
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open FiniteCut ConvexDomain PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ)

omit [DiscreteTopology Γ] in
/-- A whole actual lift line meeting the actual carrier path component
belongs to that SAME component, with no simplicity/disjointness premise. -/
theorem line_subset_pathComponent (x : ℍ) (hx : x ∈ pathComponentIn (upstairsCut Γ F) z)
    (L : Set ℍ) (hL : L ∈ liftLines Γ F) (hxL : x ∈ L) :
    L ⊆ pathComponentIn (upstairsCut Γ F) z := by
  obtain ⟨c, hc, γ, he⟩ := hL
  have hnorm : L = range (conjugateAxis (liftFrame Γ c γ)) :=
    he.trans (axisLift_eq_normalized Γ c γ)
  have hp : IsPathConnected L := by
    rw [hnorm]
    exact isPathConnected_range (isometry_conjugateAxis _).continuous
  have hLcut : L ⊆ upstairsCut Γ F := by
    rw [upstairsCut_eq_union]
    intro y hy
    exact mem_iUnion₂.mpr ⟨L, ⟨c, hc, γ, he⟩, hy⟩
  intro y hy
  exact hx.trans ((hp.joinedIn x hxL y hy).mono hLcut)

omit [DiscreteTopology Γ] in
/-- All actual lift lines through a boundary point of this actual carrier
component coincide with the SAME genuine convex boundary wall. -/
theorem line_eq_wall_of_point (C : Set ℍ) (hC : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hPC : pathComponentIn (upstairsCut Γ F) z ⊆ C)
    (x : ℍ) (hx : x ∈ pathComponentIn (upstairsCut Γ F) z) (hxi : x ∈ i.val)
    (L : Set ℍ) (hL : L ∈ liftLines Γ F) (hxL : x ∈ L) : L = i.val := by
  have hLC := (line_subset_pathComponent Γ F z x hx L hL hxL).trans hPC
  obtain ⟨c, hc, γ, he⟩ := hL
  have hnorm : L = range (conjugateAxis (liftFrame Γ c γ)) :=
    he.trans (axisLift_eq_normalized Γ c γ)
  obtain ⟨t, ht⟩ := hnorm ▸ hxL
  exact hnorm.trans (CoreBoundary.geodesic_eq_wall_of_meet C hC o ho i _
    (hnorm ▸ hLC) t (ht.symm ▸ hxi))

end WP.V5.Stage1.CarrierWall
