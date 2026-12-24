import Papers.WP.Proof.Geometry.ActualChamberCoarsening
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area

/-! Physical area in an actual coarse chamber is the sum of its actual
fine chambers. Only the removed geodesic traces are omitted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge WP.Geometry.HyperbolicModel

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Every point of the coarse chamber off the fine cut belongs to a
unique fine open component over the same coarse component. -/
theorem native_coarse_chamber_diff_cut_eq_union
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (w : Components Δ E) :
    componentImage Δ E w \ cutTrace Δ F =
      ⋃ v : {a : Components Δ F // nativeCoarsenVertex Δ F E hEF a = w},
        componentImage Δ F v.val := by
  ext x
  constructor
  · rintro ⟨hx,hF⟩
    let p : complement Δ F := ⟨x,hF⟩
    let v := ConnectedComponents.mk p
    have hv : nativeCoarsenVertex Δ F E hEF v = w := by
      rw [nativeCoarsenVertex_of_point Δ F E hEF p]
      exact (componentImage_iff Δ E w _).mp hx
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,(componentImage_iff Δ F v p).mpr rfl⟩
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    exact ⟨v.property ▸ native_coarse_chamber_contains_fine Δ F E hEF v.val hv,
      ambient_image_subset Δ F _ hv⟩

/-- No physical mass disappears when a finite family of actual geodesic
cuffs is reglued inside a given component. -/
theorem native_coarse_chamber_area_eq_tsum
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (w : Components Δ E)
    [Countable (Components Δ F)] :
    OrbitSurface.area Δ (componentImage Δ E w) =
      ∑' v : {a : Components Δ F // nativeCoarsenVertex Δ F E hEF a = w},
        OrbitSurface.area Δ (componentImage Δ F v.val) := by
  rw [←measure_sdiff_null (MarkedCut.cutTrace_area_zero Δ F),
    native_coarse_chamber_diff_cut_eq_union Δ F E hEF w]
  apply measure_iUnion
  · intro c d h
    exact componentImages_disjoint Δ F (Subtype.val_injective.ne h)
  · intro c
    exact (componentImage_open Δ F c.val).measurableSet

/-- Every physical coarse chamber contains a fine chamber. The fine
cuff traces have zero area, whereas each coarse chamber has positive area. -/
theorem native_coarsen_vertex_surjective
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) :
    Function.Surjective (nativeCoarsenVertex Δ F E hEF) := by
  intro w
  let z := lift Δ E w
  have hz := lift_mem Δ E w
  have hPos : 0 < OrbitSurface.area Δ (componentImage Δ E w) :=
    WP.V5.Stage1.CollisionCoreEscape.actual_open_projection_area_positive Δ (cutComponent Δ E z)
      (cutComponent_open Δ E z) ⟨z,mem_cutComponent Δ E z hz⟩
  have hNe : (componentImage Δ E w \ cutTrace Δ F).Nonempty := by
    by_contra h
    have hSub : componentImage Δ E w ⊆ cutTrace Δ F := fun x hx => by
      by_contra hF
      exact h ⟨x,hx,hF⟩
    have hh := measure_mono_null hSub (MarkedCut.cutTrace_area_zero Δ F)
    exact hPos.ne' hh
  obtain ⟨x,hx⟩ := hNe
  rw [native_coarse_chamber_diff_cut_eq_union Δ F E hEF w] at hx
  obtain ⟨v,_⟩ := mem_iUnion.mp hx
  exact ⟨v.val,v.property⟩

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
