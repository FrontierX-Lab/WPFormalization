import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPHyperbolicDevelopingVolume

/-! A genuine developing chart above the original marked projection has
the exact original quotient area, without choosing a new inverse branch. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane

/-- Where the original quotient projection agrees with the developing
chart, its hyperbolic volume is exactly the original intrinsic area. -/
theorem actualWPClosedOrbitDevelopingVolume_of_projection
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → OrbitSurface Γ) (hf : MeasurableEmbedding f)
    (e : OpenPartialHomeomorph X ℍ)
    (hProjection : ∀ x ∈ e.source, OrbitSurface.projection Γ (e x) = f x) :
    (Measure.comap f (OrbitSurface.area Γ)).restrict e.source =
      actualWPHyperbolicDevelopingVolume e := by
  ext B hB
  rw [Measure.restrict_apply hB, hf.comap_apply, actualWPHyperbolicDevelopingVolume_apply e hB]
  let E : e.source ≃ₜ e.target :=
    { toFun := fun x => ⟨e x.val, e.map_source x.property⟩
      invFun := fun y => ⟨e.symm y.val, e.map_target y.property⟩
      left_inv := fun x => Subtype.ext (e.left_inv x.property)
      right_inv := fun y => Subtype.ext (e.right_inv y.property)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp e.continuousOn).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.mp e.symm.continuousOn).subtype_mk _ }
  let g : e.source → ℍ := fun x => (E x).val
  have hg : MeasurableEmbedding g :=
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp
      E.toMeasurableEquiv.measurableEmbedding
  let W : Set ℍ := e '' (B ∩ e.source)
  have hW : MeasurableSet W := by
    have hEq : W = g '' ((Subtype.val : e.source → X) ⁻¹' B) := by
      ext z
      constructor
      · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
        exact ⟨⟨x, hs⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    rw [hEq]
    exact hg.measurableSet_image' (measurable_subtype_coe hB)
  have hInj : InjOn (OrbitSurface.projection Γ) W := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
    rw [hProjection x hx.2, hProjection y hy.2] at heq
    exact congrArg e (hf.injective heq)
  have hImage : OrbitSurface.projection Γ '' W = f '' (B ∩ e.source) := by
    change OrbitSurface.projection Γ '' (e '' (B ∩ e.source)) = _
    rw [image_image]
    exact (show EqOn (OrbitSurface.projection Γ ∘ e) f (B ∩ e.source) from
      fun x hx => hProjection x hx.2).image_eq
  rw [← hImage, OrbitSurface.area_image Γ hW hInj]

end WP.V5.GenuineChildCut
