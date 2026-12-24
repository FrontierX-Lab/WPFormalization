import Papers.WP.Proof.Local.FunnelConfinement.WallComponent

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- The true outside halfplane's frontier is the SAME entire boundary wall.
No quotient model or funnel-coordinate identification is assumed. -/
theorem frontier_wallOutside (C : Set UpperHalfPlane) (o : UpperHalfPlane)
    (ho : o ∈ interior C) (i : BoundaryWall C) :
    frontier (wallOutside C o ho i)=i.val := by
  let P := wallFrame C o ho i
  let f : UpperHalfPlane → ℝ := fun z => (P⁻¹ • z).re
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hOpen : IsOpenMap f := UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul P⁻¹).isOpenMap
  have he := hOpen.preimage_frontier_eq_frontier_preimage hf (Iio 0)
  change frontier (f ⁻¹' Iio 0)=i.val
  rw [←he,frontier_Iio]
  ext z
  rw [←(wallFrame_spec C o ho i).1]
  change f z=0 ↔ z ∈ range (WP.Geometry.HyperbolicModel.Axial.conjugateAxis P)
  exact (frame_axis_iff P z).symm

/-- Preserving a genuine root exterior preserves its physical full wall.
This is proved from actual PSL homeomorphisms and actual frontiers. -/
theorem wall_preserved_of_exterior_preserved (C : Set UpperHalfPlane) (o : UpperHalfPlane)
    (ho : o ∈ interior C) (i : BoundaryWall C) (g : PSL2)
    (hU : g • wallOutside C o ho i=wallOutside C o ho i) : g • i.val=i.val := by
  have he := (Homeomorph.smul g).image_frontier (wallOutside C o ho i)
  change (fun z : UpperHalfPlane => g • z) '' frontier (wallOutside C o ho i)=
    frontier ((fun z : UpperHalfPlane => g • z) '' wallOutside C o ho i) at he
  change (fun z : UpperHalfPlane => g • z) '' wallOutside C o ho i=wallOutside C o ho i at hU
  rw [hU,frontier_wallOutside] at he
  exact he

end WP.V5.Local.FunnelMover
