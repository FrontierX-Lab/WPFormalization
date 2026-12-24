import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreInvariance

/-! An actual one-cuff cut sum does not depend on the coordinates of its
embedded convex core. This uses the physical side containing the cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups Classical

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover

universe u v

variable {B K : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
  (C : CoreCoordinateRealization B.surface Γ) (E : CoreCoordinateRealization K.surface Γ)

private def sameCoreCurve (γ : B.curves.Primitive) : K.curves.Primitive :=
  K.curves.classOf (E.markedAxisEquiv (C.markedAxisEquiv.symm (B.curves.representative γ)))

private theorem sameCoreCurve_self (γ : B.curves.Primitive) :
    sameCoreCurve C C γ = γ :=
  (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
    (B.curves.class_representative γ)

private theorem sameCoreCurve_roundTrip (γ : B.curves.Primitive) :
    sameCoreCurve E C (sameCoreCurve C E γ) = γ := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let b := E.markedAxisEquiv.symm (K.curves.representative (sameCoreCurve C E γ))
  have h : K.curves.classOf (E.markedAxisEquiv b) = K.curves.classOf (E.markedAxisEquiv a) :=
    sameCoreCurve_self E (sameCoreCurve C E γ)
  exact ((C.marked_axis_class_eq_iff B.curves b a).mpr
    ((E.marked_axis_class_eq_iff K.curves b a).mp h)).trans (sameCoreCurve_self C γ)

private theorem sameCoreCurve_length (γ : B.curves.Primitive) :
    K.curves.length (sameCoreCurve C E γ) = B.curves.length γ := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  calc
    _ = a.period := (E.marked_axis_class_length_trace K.curves a).1
    _ = B.curves.length γ := by
      have h := (C.marked_axis_class_length_trace B.curves a).1
      rw [show B.curves.classOf (C.markedAxisEquiv a) = γ from sameCoreCurve_self C γ] at h
      exact h.symm

private theorem any_cuff_root_mem_boundary (R : BoundaryRealization B) (j : Fin B.boundaries) :
    curveParam B (R.curve j) 0 ∈ intrinsicBoundary B := by
  rw [←R.cover]
  exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ (mem_range_self 0)⟩

private theorem one_cuff_boundary_eq_trace (R : BoundaryRealization B)
    (hB : B.boundaries = 1) (j : Fin B.boundaries) :
    intrinsicBoundary B = B.curves.trace (R.curve j) := by
  let : Subsingleton (Fin B.boundaries) := by rw [hB]; infer_instance
  rw [←R.cover]
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rwa [Subsingleton.elim i j] at hi
  · intro hz
    exact mem_iUnion.mpr ⟨j,hz⟩

include C E in
theorem one_cuff_weighted_cut_eq_of_shared_core
    (R : BoundaryRealization B) (hB : B.boundaries = 1) (j : Fin B.boundaries)
    (Q : BoundaryRealization K) (i : Fin K.boundaries) (d A : ℝ) (F : ℝ → ℝ≥0∞) :
    let weight {V : BorderedGeometry.{u,v}} (p : V.surface.Point) (γ : V.curves.Primitive) :=
      if SimpleTrace V γ ∧ V.curves.trace γ ⊆ intrinsicInterior V ∧
        (V.surface.area ((V.curves.trace γ)ᶜ \
          connectedComponentIn (V.curves.trace γ)ᶜ p)).toReal = A
      then F (V.curves.length γ) else 0
    (∑ γ ∈ B.curves.short d, weight (curveParam B (R.curve j) 0) γ) =
      ∑ γ ∈ K.curves.short d, weight (curveParam K (Q.curve i) 0) γ := by
  classical
  dsimp only
  have hShort {B K : BorderedGeometry.{u,v}}
      (C : CoreCoordinateRealization B.surface Γ) (E : CoreCoordinateRealization K.surface Γ)
      (γ : B.curves.Primitive) (hγ : γ ∈ B.curves.short d) :
      sameCoreCurve C E γ ∈ K.curves.short d := by
    rw [K.curves.mem_short]
    change K.curves.length (sameCoreCurve C E γ) ≤ d
    rw [sameCoreCurve_length C E γ]
    exact (B.curves.mem_short d γ).mp hγ
  refine Finset.sum_bij' (fun γ _ => sameCoreCurve C E γ) (fun γ _ => sameCoreCurve E C γ)
    (hShort C E) (hShort E C) (fun γ _ => sameCoreCurve_roundTrip C E γ)
      (fun γ _ => sameCoreCurve_roundTrip E C γ) ?_
  intro γ _
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let τ := sameCoreCurve C E γ
  let root := curveParam B (R.curve j) 0
  let root' := curveParam K (Q.curve i) 0
  let T := range (markedAxisCorePoint a)
  let p := E.point.symm root'
  have hc : B.curves.classOf (C.markedAxisEquiv a) = γ := sameCoreCurve_self C γ
  have ht : K.curves.classOf (E.markedAxisEquiv a) = τ := rfl
  have hBT : B.curves.trace γ = C.point '' T := by
    simpa only [hc] using (C.marked_axis_class_length_trace B.curves a).2
  have hKT : K.curves.trace τ = E.point '' T := (E.marked_axis_class_length_trace K.curves a).2
  have hs : SimpleTrace B γ ↔ SimpleTrace K τ := by
    rw [←hc,←ht,C.marked_axis_class_simple_iff,E.marked_axis_class_simple_iff]
  have hInt : B.curves.trace γ ⊆ intrinsicInterior B ↔ K.curves.trace τ ⊆ intrinsicInterior K := by
    rw [hBT,hKT,←C.image_marked_core_interior,←E.image_marked_core_interior,
      image_subset_image_iff C.point.injective,image_subset_image_iff E.point.injective]
  have hRoot : C.point p ∈ B.curves.trace (R.curve j) := by
    have hP : p ∈ {x : CorePoint Γ | ∃ z ∈ frontier (coreDomain Γ.val.group),
        projection Γ z = x.val} := by
      have hBd : E.point p ∈ intrinsicBoundary K := by
        rw [E.point.apply_symm_apply]
        exact any_cuff_root_mem_boundary Q i
      rw [←E.image_marked_core_boundary] at hBd
      exact E.point.injective.mem_set_image.mp hBd
    have hBd : C.point p ∈ intrinsicBoundary B := by
      rw [←C.image_marked_core_boundary]
      exact mem_image_of_mem _ hP
    rwa [one_cuff_boundary_eq_trace R hB j] at hBd
  change (if SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
      (B.surface.area ((B.curves.trace γ)ᶜ \
        connectedComponentIn (B.curves.trace γ)ᶜ root)).toReal = A
    then F (B.curves.length γ) else 0) =
    (if SimpleTrace K τ ∧ K.curves.trace τ ⊆ intrinsicInterior K ∧
      (K.surface.area ((K.curves.trace τ)ᶜ \
        connectedComponentIn (K.curves.trace τ)ᶜ root')).toReal = A
    then F (K.curves.length τ) else 0)
  by_cases hInterior : B.curves.trace γ ⊆ intrinsicInterior B
  · have hInterior' := hInt.mp hInterior
    have hComp : connectedComponentIn (B.curves.trace γ)ᶜ (C.point p) =
        connectedComponentIn (B.curves.trace γ)ᶜ root :=
      rooted_interiorCut_component_eq_on_cuff R j γ hInterior
        (mem_image_of_mem _ (mem_range_self (0 : ℝ))) hRoot
    have hAreaB := C.marked_away_root_area T p
    rw [←hBT,hComp] at hAreaB
    have hAreaK := E.marked_away_root_area T p
    rw [←hKT,E.point.apply_symm_apply] at hAreaK
    rw [hAreaB,hAreaK,hs,sameCoreCurve_length C E γ]
    simp only [hInterior,hInterior',true_and]
  · have hInterior' : ¬ K.curves.trace τ ⊆ intrinsicInterior K := mt hInt.mpr hInterior
    simp only [hInterior,hInterior',false_and,and_false,ite_false]

end WP.V5.Local.BorderedSource
