import Papers.WP.Proof.Geometry.ActualReflectionChamberCover
import Papers.WP.Proof.Geometry.ActualPrimitiveWallStabilizer

/-! The exact exterior components of the original convex domain are the
full open halfplanes at its physical frontier walls. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial PrimitiveAxisBridge WP.Geometry.HyperbolicGaussBonnet

variable (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)

theorem isOpen_wallOutside (i : BoundaryWall C) : IsOpen (wallOutside C o ho i) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The physical complete wall is exactly the frontier of its actual
outside halfplane. -/
theorem wallOutside_frontier (i : BoundaryWall C) :
    frontier (wallOutside C o ho i) = i.val := by
  let P := wallFrame C o ho i
  have hClosed : IsClosed {z : ℍ | (P⁻¹ • z).re ≤ 0} :=
    isClosed_le (by fun_prop) continuous_const
  have hLim : closure (wallOutside C o ho i) ⊆ {z : ℍ | (P⁻¹ • z).re ≤ 0} :=
    closure_minimal (fun _ h => (show (P⁻¹ • _ : ℍ).re < 0 from h).le) hClosed
  have hAxis : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hOpen := isOpen_wallOutside C o ho i
  rw [frontier,hOpen.interior_eq]
  ext z
  constructor
  · rintro ⟨hz,hzneg⟩
    rw [← hAxis,frame_axis_iff]
    exact le_antisymm (hLim hz) (le_of_not_gt hzneg)
  · intro hz
    have hy := hAxis.symm ▸ hz
    refine ⟨axis_subset_closure_negative P hy,?_⟩
    change ¬ (P⁻¹ • z).re < 0
    rw [(frame_axis_iff P z).mp hy]
    exact lt_irrefl 0

/-- Every point of a physical wall's halfplane lies in the same whole
connected component of the original complement. -/
theorem wallOutside_eq_connectedComponentIn (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) {x : ℍ}
    (hx : x ∈ wallOutside C o ho i) :
    wallOutside C o ho i = connectedComponentIn Cᶜ x := by
  let K := ⋃ j : {j : BoundaryWall C // j ≠ i}, wallOutside C o ho j.val
  have hK : IsOpen K := isOpen_iUnion (fun j => isOpen_wallOutside C o ho j.val)
  have hDis : Disjoint (wallOutside C o ho i) K := by
    apply Set.disjoint_left.mpr
    intro y hiy hy
    obtain ⟨j,hjy⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp
      (wallOutside_pairwise_disjoint C hc hconv hgeo o ho (Ne.symm j.property)) hiy hjy
  have hCover : Cᶜ ⊆ wallOutside C o ho i ∪ K := by
    intro y hy
    obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho y hy
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have hSide : wallOutside C o ho i ⊆ Cᶜ :=
    fun _ hw hin => Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hw hin
  apply Subset.antisymm ((wallOutside_preconnected C o ho i).subset_connectedComponentIn hx hSide)
  rcases isPreconnected_connectedComponentIn.subset_or_subset
      (isOpen_wallOutside C o ho i) hK hDis ((connectedComponentIn_subset _ _).trans hCover) with h | h
  · exact h
  · exact (Set.disjoint_left.mp hDis hx (h (mem_connectedComponentIn (hSide hx)))).elim

variable (G : Subgroup SL(2, ℝ)) (hInv : Invariant G C)

include hInv in
/-- Any original deck map identifying two points of the same actual
outside halfplane preserves its full physical wall. -/
theorem deck_image_same_outside_preserves_wall (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (i : BoundaryWall C) (g : G) {x : ℍ}
    (hx : x ∈ wallOutside C o ho i) (hg : g • x ∈ wallOutside C o ho i) :
    (fun z : ℍ => g • z) '' i.val = i.val := by
  let E : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
  have hImage : E '' C = C := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hInv g w hw
    · intro hz
      exact ⟨g⁻¹ • z,hInv g⁻¹ z hz,smul_inv_smul g z⟩
  have hx' : x ∈ Cᶜ := fun hxC =>
    Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hx hxC
  have hComp := E.image_connectedComponentIn hx'
  rw [E.image_compl,hImage,←wallOutside_eq_connectedComponentIn C o ho hc hconv hgeo i hx] at hComp
  change E '' wallOutside C o ho i = connectedComponentIn Cᶜ (g • x) at hComp
  rw [← wallOutside_eq_connectedComponentIn C o ho hc hconv hgeo i hg] at hComp
  change E '' i.val = i.val
  rw [← wallOutside_frontier C o ho i, E.image_frontier, hComp]

include hInv in
set_option maxHeartbeats 900000 in
-- The exact subgroup action and the original SL action are definitionally the same.
/-- On one actual funnel, the original quotient fibres are precisely the
original cyclic fibres of the primitive geodesic at its frontier. -/
theorem wallOutside_projection_eq_iff_zpower [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (i : BoundaryWall C) (u : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup G) univ)
    (hu : range u.axis = i.val) {x y : ℍ}
    (hx : x ∈ wallOutside C o ho i) (hy : y ∈ wallOutside C o ho i) :
    OrbitSurface.projection G x = OrbitSurface.projection G y ↔
      ∃ n : ℤ, (((deckEquiv G).symm u.deck : G) : SL(2, ℝ)) ^ n • x = y := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x y).mp h
    have hgy : g • x ∈ wallOutside C o ho i := hg.symm ▸ hy
    have hEq := deck_image_same_outside_preserves_wall C o ho G hInv hc hconv hgeo i g hx hgy
    have hAxis (t : ℝ) : (g : SL(2, ℝ)) • u.axis t ∈ range u.axis := by
      rw [hu,←hEq]
      exact mem_image_of_mem _ (hu ▸ mem_range_self t)
    obtain ⟨n,hn⟩ := PrimitiveAxisBridge.primitive_axis_stabilizer_eq_zpower G u g hAxis
    change (g : SL(2, ℝ)) • x = y at hg
    exact ⟨n,by simpa only [hn,Subgroup.coe_zpow] using hg⟩
  · rintro ⟨n,hn⟩
    apply (OrbitSurface.projection_eq_iff G x y).mpr
    refine ⟨((deckEquiv G).symm u.deck : G)^n,?_⟩
    change ((↑(((deckEquiv G).symm u.deck : G) ^ n) : SL(2, ℝ))) • x = y
    rw [Subgroup.coe_zpow]
    exact hn

end WP.Geometry.HyperbolicModel.ConvexDomain
