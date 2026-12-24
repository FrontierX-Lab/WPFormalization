import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FunnelWallModel

/-! The actual quotient exterior components are indexed by the original
boundary circles. This file compares the full wall and exterior lift orbits. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.FunnelMover

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local.FunnelConfinement WP.V5.Stage1.CyclicMetric

/-- A specified genuine lift point on the exterior of an actual wall. -/
def wallOutsidePoint (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) : ℍ :=
  wallFrame C o ho i • (⟨⟨-1, 1⟩, by norm_num⟩ : ℍ)

@[simp] theorem wallOutsidePoint_mem (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) :
    wallOutsidePoint C o ho i ∈ wallOutside C o ho i := by
  change ((wallFrame C o ho i)⁻¹ • wallOutsidePoint C o ho i).re < 0
  rw [wallOutsidePoint, inv_smul_smul]
  norm_num

variable (Γ : Subgroup SL(2, ℝ))

/-- A genuine deck motion transports an entire exterior halfplane together
with its original wall. -/
theorem deck_image_wallOutside (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (g : Γ) :
    ∃ j : BoundaryWall C,
      (fun z : ℍ => g • z) '' wallOutside C o ho i = wallOutside C o ho j ∧
      (fun z : ℍ => g • z) '' i.val = j.val := by
  let x := wallOutsidePoint C o ho i
  have hx : x ∈ wallOutside C o ho i := wallOutsidePoint_mem C o ho i
  have hxC : x ∉ C := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hx
  have hgx : g • x ∉ C := by
    intro h
    have he := hInv g⁻¹ (g • x) h
    rw [inv_smul_smul] at he
    exact hxC he
  let U := (imageDomain Γ C)ᶜ
  have hpre : OrbitSurface.projection Γ ⁻¹' U = Cᶜ := by
    dsimp only [U]
    rw [preimage_compl, preimage_imageDomain Γ C hInv]
  have hxU : OrbitSurface.projection Γ x ∈ U := by
    change x ∈ OrbitSurface.projection Γ ⁻¹' U
    rwa [hpre]
  obtain ⟨j, _, hj⟩ := exists_root_component_wall C hc hconv hgeo o ho (g • x) hgx
  have hi := complement_component_eq_wallOutside C hc hconv o ho i x hx
  have hmove := deck_image_component Γ U x hxU g
  rw [hpre, hi, hj] at hmove
  refine ⟨j, hmove, ?_⟩
  have hFr := (Homeomorph.smul (g : SL(2, ℝ))).image_frontier (wallOutside C o ho i)
  change (fun z : ℍ => g • z) '' frontier (wallOutside C o ho i) =
    frontier ((fun z : ℍ => g • z) '' wallOutside C o ho i) at hFr
  rwa [hmove, frontier_wallOutside, frontier_wallOutside] at hFr

/-- If the actual walls touch the same original projected point, their
outside halfplanes have the same original quotient image. -/
theorem wallOutside_image_eq_of_wall_collision (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C)
    {x y : ℍ} (hx : x ∈ i.val) (hy : y ∈ j.val)
    (he : OrbitSurface.projection Γ x = OrbitSurface.projection Γ y) :
    OrbitSurface.projection Γ '' wallOutside C o ho i =
      OrbitSurface.projection Γ '' wallOutside C o ho j := by
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
  obtain ⟨j', hj', hw⟩ := deck_image_wallOutside Γ C hInv hc hconv hgeo o ho i g
  have hy' : y ∈ j'.val := hw ▸ ⟨x, hx, hg⟩
  have hjj : j' = j := by
    by_contra hn
    exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo j' j hn) hy' hy
  subst j'
  rw [← hj', image_image]
  congr 1
  funext z
  exact (OrbitSurface.projection_smul Γ g z).symm

/-- A collision of projected exterior points identifies the exact projected
wall, including all its original formal occurrences. -/
theorem wall_image_eq_of_exterior_collision (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C)
    {x y : ℍ} (hx : x ∈ wallOutside C o ho i) (hy : y ∈ wallOutside C o ho j)
    (he : OrbitSurface.projection Γ x = OrbitSurface.projection Γ y) :
    OrbitSurface.projection Γ '' i.val = OrbitSurface.projection Γ '' j.val := by
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp he
  obtain ⟨j', hj', hw⟩ := deck_image_wallOutside Γ C hInv hc hconv hgeo o ho i g
  have hy' : y ∈ wallOutside C o ho j' := hj' ▸ ⟨x, hx, hg⟩
  have hjj : j' = j := by
    by_contra hn
    exact Set.disjoint_left.mp (wallOutside_pairwise_disjoint C hc hconv hgeo o ho hn) hy' hy
  subst j'
  rw [← hw, image_image]
  congr 1
  funext z
  exact (OrbitSurface.projection_smul Γ g z).symm

/-- The original projected outer halfplane is exactly the connected
exterior component of any of its points. -/
theorem projected_wallOutside_eq_component [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (x : ℍ) (hx : x ∈ wallOutside C o ho i) :
    OrbitSurface.projection Γ '' wallOutside C o ho i =
      connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x) := by
  let : LocallyPathConnectedSpace ℍ :=
    WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let F := connectedComponentIn (imageDomain Γ C)ᶜ (OrbitSurface.projection Γ x)
  have hxC : x ∉ C := Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hx
  have hπ : OrbitSurface.projection Γ x ∉ imageDomain Γ C := by
    intro h
    apply hxC
    rw [← preimage_imageDomain Γ C hInv]
    exact h
  have hxF : OrbitSurface.projection Γ x ∈ F := mem_connectedComponentIn hπ
  have hF : IsOpen F := (imageDomain_closed Γ C hInv hc).isOpen_compl.connectedComponentIn
  let : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.mp
    (hF.isConnected_iff_isPathConnected.mp ⟨⟨_, hxF⟩, isPreconnected_connectedComponentIn⟩)
  have hW := (WP.V5.Local.ConformalWitness.AnchoredHull.actual_exterior_lift_component
    Γ C hInv x hxC).trans (complement_component_eq_wallOutside C hc hconv o ho i x hx)
  have h := inclusion_image_component_eq_region Γ F x hxF
  rw [hW, image_image] at h
  exact h

end WP.V5.Local.FunnelMover
