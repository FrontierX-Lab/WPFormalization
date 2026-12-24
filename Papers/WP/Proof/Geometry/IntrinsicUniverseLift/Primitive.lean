import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Surface

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.IntrinsicULift
open Set MeasureTheory
open WP.External.HyperbolicPacking

/-- The SAME complete primitive classes and physical axes, with class labels
only wrapped by ULift. No new geodesic or short-list field is assumed. -/
def liftCurves {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S) :
    PrimitiveGeometry.{u, v} (liftSurface.{u} S) where
  Primitive := ULift.{v} C.Primitive
  representative γ := C.representative γ.down
  classOf a := ULift.up (C.classOf a)
  class_representative γ := by
    cases γ
    exact congrArg ULift.up (C.class_representative _)
  class_eq_iff a b := by
    rw [ULift.up_inj]
    exact C.class_eq_iff a b
  period_class := C.period_class
  trace_class a := by
    change (ULift.up ∘ S.project) '' range (C.representative (C.classOf a)).axis =
      (ULift.up ∘ S.project) '' range a.axis
    rw [Set.image_comp, Set.image_comp]
    exact congrArg (fun K : Set S.Point => ULift.up '' K) (C.trace_class a)
  short L := (C.short L).map ⟨ULift.up, ULift.up_injective⟩
  mem_short L γ := by
    cases γ with
    | up γ =>
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, ULift.up_inj,
        exists_eq_right, C.mem_short]

theorem liftCurves_length {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (γ : C.Primitive) : (liftCurves.{u, v} C).length (ULift.up γ) = C.length γ := rfl

theorem liftCurves_trace {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (γ : C.Primitive) :
    (liftCurves.{u, v} C).trace (ULift.up γ) = ULift.up '' C.trace γ := by
  change (ULift.up ∘ S.project) '' range (C.representative γ).axis = _
  exact Set.image_comp _ _ _

theorem liftCurves_mem_short {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (γ : C.Primitive) (L : ℝ) :
    ULift.up γ ∈ (liftCurves.{u, v} C).short L ↔ γ ∈ C.short L := by
  change ULift.up γ ∈ (C.short L).map ⟨ULift.up, ULift.up_injective⟩ ↔ γ ∈ C.short L
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, ULift.up_inj, exists_eq_right]

theorem liftCurves_short_card {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (L : ℝ) : ((liftCurves.{u, v} C).short L).card = (C.short L).card := Finset.card_map _

def liftBordered (B : BorderedGeometry.{0, 0}) : BorderedGeometry.{u, v} where
  surface := liftSurface B.surface
  curves := liftCurves B.curves
  genus := B.genus
  cusps := B.cusps
  boundaries := B.boundaries
  euler_negative := B.euler_negative
  negativeEuler := B.negativeEuler
  euler_eq := B.euler_eq
  gauss_bonnet := by rw [liftSurface_area_univ]; exact B.gauss_bonnet

theorem liftBordered_topology (B : BorderedGeometry.{0, 0}) :
    (liftBordered.{u, v} B).genus = B.genus ∧
      (liftBordered.{u, v} B).cusps = B.cusps ∧
      (liftBordered.{u, v} B).boundaries = B.boundaries ∧
      (liftBordered.{u, v} B).negativeEuler = B.negativeEuler := ⟨rfl, rfl, rfl, rfl⟩

end WP.V5.Stage1.IntrinsicULift
