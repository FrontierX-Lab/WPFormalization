import Papers.WP.Proof.Local.BallBorel.BallMap

/-! Equality of the literal quotient areas on each measurable set in the
closed ball. The argument uses the same fixed Dirichlet transversal and the
ordinary injective-set area formula, not a new statistical/area assumption. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

/-- Actual measurable Dirichlet representatives of a quotient set. -/
def dirichletSlice (Gamma : SurfaceGroup) (s : Set (OrbitSurface Gamma)) : Set ℍ :=
  dirichletDomain Gamma ∩ projection Gamma ⁻¹' s

theorem measurableSet_dirichletSlice (Gamma : SurfaceGroup)
    (s : Set (OrbitSurface Gamma)) (hs : MeasurableSet s) :
    MeasurableSet (dirichletSlice Gamma s) :=
  (measurable_dirichletDomain Gamma).inter (hs.preimage (measurable_projection Gamma))

theorem projection_dirichletSlice (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (s : Set (OrbitSurface Gamma)) :
    projection Gamma '' dirichletSlice Gamma s = s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  · intro x hx
    have hall := (C.geometry Gamma).2.2.2.2.2.2.1
    have hx' : x ∈ projection Gamma '' dirichletDomain Gamma := by
      rw [hall]
      trivial
    obtain ⟨z, hz, rfl⟩ := hx'
    exact ⟨z, ⟨hz, hx⟩, rfl⟩

theorem projection_injective_dirichletSlice (C : QuotientClassicalGeometry)
    (Gamma : SurfaceGroup) (s : Set (OrbitSurface Gamma)) :
    Set.InjOn (projection Gamma) (dirichletSlice Gamma s) :=
  (C.geometry Gamma).2.2.2.2.2.1.mono Set.inter_subset_left

/-- Short-translation agreement makes the SAME smaller-group Dirichlet slice
injective also under the larger-group projection. -/
theorem larger_projection_injective_slice (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group)
    (s : Set (OrbitSurface H)) (hs : s ⊆ ambientClosedBall H r) :
    Set.InjOn (projection Gamma) (dirichletSlice H s) := by
  intro z hz w hw hzw
  apply projection_injective_dirichletSlice C H s hz hw
  apply subgroupProjection_ball_injective C H Gamma hHG r hshort (hs hz.2) (hs hw.2)
  exact hzw

theorem larger_projection_slice_image (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group)
    (s : Set (OrbitSurface H)) :
    projection Gamma '' dirichletSlice H s = subgroupProjection H Gamma hHG '' s := by
  calc
    _ = subgroupProjection H Gamma hHG '' (projection H '' dirichletSlice H s) := by
      rw [Set.image_image]
      rfl
    _ = _ := by rw [projection_dirichletSlice C H s]

/-- Physical quotient area agrees on every measurable subset of the smaller
closed ball and its literal natural covering image. No mass normalization or
support reduction is used. -/
theorem area_subgroupProjection_image (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group)
    (s : Set (OrbitSurface H)) (hs : MeasurableSet s)
    (hball : s ⊆ ambientClosedBall H r) :
    area Gamma (subgroupProjection H Gamma hHG '' s) = area H s := by
  have ht := measurableSet_dirichletSlice H s hs
  have hG := (C.geometry Gamma).2.2.2.2.2.2.2 (dirichletSlice H s) ht
    (larger_projection_injective_slice C H Gamma hHG r hshort s hball)
  have hH := (C.geometry H).2.2.2.2.2.2.2 (dirichletSlice H s) ht
    (projection_injective_dirichletSlice C H s)
  rw [larger_projection_slice_image C H Gamma hHG s] at hG
  rw [projection_dirichletSlice C H s] at hH
  exact hG.trans hH.symm

end WP.V5.Local.BallBorel
