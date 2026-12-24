import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates
import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates

/-! Two physical realizations of the same marked core carry the
same original unoriented primitive classes and their full traces. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

open Set

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

universe u v x y

variable {B : BorderedGeometry.{u,v}} {D : BorderedGeometry.{x,y}} {Γ : SurfaceGroup}
  (C : CoreCoordinateRealization B.surface Γ) (K : CoreCoordinateRealization D.surface Γ)

private def sameCorePrimitiveMap (c : B.curves.Primitive) : D.curves.Primitive :=
  D.curves.classOf (K.markedAxisEquiv (C.markedAxisEquiv.symm (B.curves.representative c)))

private theorem sameCorePrimitiveMap_class (a : PSLAxis Γ) :
    sameCorePrimitiveMap C K (B.curves.classOf (C.markedAxisEquiv a)) =
      D.curves.classOf (K.markedAxisEquiv a) := by
  let q := B.curves.classOf (C.markedAxisEquiv a)
  let b := C.markedAxisEquiv.symm (B.curves.representative q)
  have hq : B.curves.classOf (C.markedAxisEquiv b) = B.curves.classOf (C.markedAxisEquiv a) := by
    rw [C.markedAxisEquiv.apply_symm_apply (B.curves.representative q)]
    exact B.curves.class_representative q
  exact (K.marked_axis_class_eq_iff D.curves b a).mpr
    ((C.marked_axis_class_eq_iff B.curves b a).mp hq)

/-- Each primitive is carried by its own marked unoriented deck orbit.
The inverse uses the same marking and returns the actual original class. -/
def sameMarkedCorePrimitiveEquiv : B.curves.Primitive ≃ D.curves.Primitive where
  toFun := sameCorePrimitiveMap C K
  invFun := sameCorePrimitiveMap K C
  left_inv c := by
    let a := C.markedAxisEquiv.symm (B.curves.representative c)
    change sameCorePrimitiveMap K C (D.curves.classOf (K.markedAxisEquiv a)) = c
    rw [sameCorePrimitiveMap_class K C]
    rw [C.markedAxisEquiv.apply_symm_apply (B.curves.representative c)]
    exact B.curves.class_representative c
  right_inv c := by
    let a := K.markedAxisEquiv.symm (D.curves.representative c)
    change sameCorePrimitiveMap C K (B.curves.classOf (C.markedAxisEquiv a)) = c
    rw [sameCorePrimitiveMap_class C K]
    rw [K.markedAxisEquiv.apply_symm_apply (D.curves.representative c)]
    exact D.curves.class_representative c

theorem sameMarkedCorePrimitiveEquiv_length_trace (c : B.curves.Primitive) :
    let c' := sameMarkedCorePrimitiveEquiv C K c
    D.curves.length c' = B.curves.length c ∧
      D.curves.trace c' = (K.point ∘ C.point.symm) '' B.curves.trace c := by
  intro c'
  let a := C.markedAxisEquiv.symm (B.curves.representative c)
  have ha : B.curves.classOf (C.markedAxisEquiv a) = c := by
    rw [C.markedAxisEquiv.apply_symm_apply (B.curves.representative c)]
    exact B.curves.class_representative c
  have hB := C.marked_axis_class_length_trace B.curves a
  rw [ha] at hB
  have hD := K.marked_axis_class_length_trace D.curves a
  change D.curves.length (D.curves.classOf (K.markedAxisEquiv a)) = _ ∧
    D.curves.trace (D.curves.classOf (K.markedAxisEquiv a)) = _
  rw [hD.1,hB.1,hD.2,hB.2,image_image]
  simp

/-- The same point map identifies the actual open interiors, including
the distinction between the inherited boundary and internal primitives. -/
theorem sameMarkedCore_image_intrinsicInterior :
    (K.point ∘ C.point.symm) '' intrinsicInterior B = intrinsicInterior D := by
  rw [← C.image_marked_core_interior, ← K.image_marked_core_interior, image_image]
  simp

theorem sameMarkedCorePrimitiveEquiv_interior_iff (c : B.curves.Primitive) :
    D.curves.trace (sameMarkedCorePrimitiveEquiv C K c) ⊆ intrinsicInterior D ↔
      B.curves.trace c ⊆ intrinsicInterior B := by
  rw [(sameMarkedCorePrimitiveEquiv_length_trace C K c).2, ← sameMarkedCore_image_intrinsicInterior C K]
  constructor
  · intro h p hp
    obtain ⟨q,hq,he⟩ := h (mem_image_of_mem _ hp)
    exact (C.point.symm.injective (K.point.injective he)) ▸ hq
  · exact image_mono

/-- With the same marked anchor point, the two physical away components
have exactly the same area. -/
theorem sameMarkedCorePrimitiveEquiv_away_area (c : B.curves.Primitive) (p : B.surface.Point) :
    let c' := sameMarkedCorePrimitiveEquiv C K c
    let p' := (K.point ∘ C.point.symm) p
    D.surface.area ((D.curves.trace c')ᶜ \ connectedComponentIn (D.curves.trace c')ᶜ p') =
      B.surface.area ((B.curves.trace c)ᶜ \ connectedComponentIn (B.curves.trace c)ᶜ p) := by
  intro c' p'
  let a := C.markedAxisEquiv.symm (B.curves.representative c)
  let p₀ := C.point.symm p
  have ha : B.curves.classOf (C.markedAxisEquiv a) = c := by
    rw [C.markedAxisEquiv.apply_symm_apply (B.curves.representative c)]
    exact B.curves.class_representative c
  have hB := (C.marked_axis_class_length_trace B.curves a).2
  rw [ha] at hB
  have hD : D.curves.trace c' = K.point '' range (markedAxisCorePoint a) :=
    (K.marked_axis_class_length_trace D.curves a).2
  have hp : C.point p₀ = p := C.point.apply_symm_apply p
  rw [hD,hB,← hp]
  exact (K.marked_away_root_area (range (markedAxisCorePoint a)) p₀).trans
    (C.marked_away_root_area (range (markedAxisCorePoint a)) p₀).symm

end WP.V5.Local.BorderedSource
