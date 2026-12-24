import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPHyperbolicDevelopingVolume

/-! At zero defect the actual developing area is the original quotient
area of the same marked hyperbolic surface. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original covering branch identifies the exact chart area with
the canonical area on its real quotient domain. -/
theorem actualWPClosedOrbitArea_localInverse_image (a : ℍ) {W : Set (OrbitSurface Γ)}
    (hW : MeasurableSet W) (hSource : W ⊆ (OrbitSurface.localInverse Γ a).source) :
    (volume : Measure ℍ) (OrbitSurface.localInverse Γ a '' W) = OrbitSurface.area Γ W := by
  let E := OrbitSurface.localInverse Γ a
  have hImage : E '' W = OrbitSurface.projection Γ ⁻¹' W ∩ E.target := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, E.map_source (hSource hx)⟩
      change OrbitSurface.projection Γ (E x) ∈ W
      rw [← OrbitSurface.localInverse_symm Γ a, E.left_inv (hSource hx)]
      exact hx
    · rintro ⟨hy, ht⟩
      exact ⟨OrbitSurface.projection Γ y, hy, by
        rw [← OrbitSurface.localInverse_symm Γ a]; exact E.right_inv ht⟩
  have hUpper : MeasurableSet (E '' W) := by
    rw [hImage]
    exact ((OrbitSurface.measurable_projection Γ) hW).inter E.open_target.measurableSet
  have hInj : InjOn (OrbitSurface.projection Γ) (E '' W) :=
    (show InjOn (OrbitSurface.projection Γ) E.target from by
      rw [← OrbitSurface.localInverse_symm Γ a]; exact E.symm.injOn).mono
        (by rw [hImage]; exact inter_subset_right)
  have hProj : OrbitSurface.projection Γ '' (E '' W) = W := by
    rw [← OrbitSurface.localInverse_symm Γ a, image_image]
    have h := show EqOn (E.symm ∘ E) id W from fun x hx => E.left_inv (hSource hx)
    exact h.image_eq.trans (image_id W)
  exact (OrbitSurface.area_image Γ hUpper hInj).symm.trans (congrArg (OrbitSurface.area Γ) hProj)

/-- A zero-defect developing chart transported from the actual orbit
surface reads the pullback of its true pre-existing quotient area. -/
theorem actualWPClosedOrbitDevelopingVolume_baseline_of_measurableEmbedding
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → OrbitSurface Γ) (hf : MeasurableEmbedding f)
    (e : OpenPartialHomeomorph X ℍ) (a : ℍ)
    (hSource : MapsTo f e.source (OrbitSurface.localInverse Γ a).source)
    (hRead : EqOn e (OrbitSurface.localInverse Γ a ∘ f) e.source) :
    (Measure.comap f (OrbitSurface.area Γ)).restrict e.source =
      actualWPHyperbolicDevelopingVolume e := by
  ext B hB
  rw [Measure.restrict_apply hB, hf.comap_apply, actualWPHyperbolicDevelopingVolume_apply e hB]
  let W := f '' (B ∩ e.source)
  have hW : MeasurableSet W := hf.measurableSet_image' (hB.inter e.open_source.measurableSet)
  have hW' : W ⊆ (OrbitSurface.localInverse Γ a).source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hSource hx.2
  have hI : e '' (B ∩ e.source) = OrbitSurface.localInverse Γ a '' W := by
    change e '' (B ∩ e.source) = OrbitSurface.localInverse Γ a '' (f '' (B ∩ e.source))
    rw [image_image]
    exact (hRead.mono inter_subset_right).image_eq
  rw [hI, actualWPClosedOrbitArea_localInverse_image Γ a hW hW']

/-- Removing the single marked point leaves all of the original
intrinsic area of the closed orbit surface. -/
theorem actualWPClosedOrbitArea_markedPoint_zero (z : ℍ) :
    OrbitSurface.area Γ ({OrbitSurface.projection Γ z} : Set (OrbitSurface Γ)) = 0 := by
  have hInj : InjOn (OrbitSurface.projection Γ) ({z} : Set ℍ) := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  have hArea := OrbitSurface.area_image Γ (measurableSet_singleton z) hInj
  rw [image_singleton] at hArea
  rw [hArea, UpperHalfPlane.volume_eq_lintegral, image_singleton]
  have hNull : ((volume : Measure ℂ).restrict ({(z : ℂ)} : Set ℂ)) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  rw [hNull, lintegral_zero_measure]

end WP.V5.GenuineChildCut
