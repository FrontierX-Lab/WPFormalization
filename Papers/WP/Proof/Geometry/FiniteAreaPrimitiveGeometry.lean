import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveSpectrum

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
open Set MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- All original PrimitiveGeometry fields on the same actual complete
finite-area quotient, including the entire finite short spectrum. The
classes are the previously constructed actual unoriented primitive deck
conjugacy classes. No compactness assumption or independent finite-list
hypothesis is introduced. -/
def primitiveGeometryOfFiniteArea : PrimitiveGeometry (quotientSurface Γ hf) where
  Primitive := Classes.Primitive Γ
  representative := Classes.representative Γ
  classOf := Classes.classOf Γ
  class_representative := Classes.class_representative Γ
  class_eq_iff := Classes.class_eq_iff Γ
  period_class := Classes.period_class Γ
  trace_class := Classes.trace_class Γ
  short := shortClassesOfFiniteArea Γ hf
  mem_short := mem_shortClassesOfFiniteArea Γ hf

@[simp] theorem finiteAreaPrimitiveGeometry_primitive :
    (primitiveGeometryOfFiniteArea Γ hf).Primitive = Classes.Primitive Γ := rfl

@[simp] theorem finiteAreaPrimitiveGeometry_representative (c : Classes.Primitive Γ) :
    (primitiveGeometryOfFiniteArea Γ hf).representative c = Classes.representative Γ c := rfl

@[simp] theorem finiteAreaPrimitiveGeometry_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (primitiveGeometryOfFiniteArea Γ hf).classOf u = Classes.classOf Γ u := rfl

@[simp] theorem finiteAreaPrimitiveGeometry_length (c : Classes.Primitive Γ) :
    (primitiveGeometryOfFiniteArea Γ hf).length c = Classes.length Γ c := rfl

@[simp] theorem finiteAreaPrimitiveGeometry_trace (c : Classes.Primitive Γ) :
    (primitiveGeometryOfFiniteArea Γ hf).trace c = Classes.trace Γ c := rfl

@[simp] theorem finiteAreaPrimitiveGeometry_short (L : ℝ) :
    (primitiveGeometryOfFiniteArea Γ hf).short L = shortClassesOfFiniteArea Γ hf L := rfl

/-- Literal original finite-spectrum field, for every real cutoff. -/
theorem finiteArea_mem_short (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ (primitiveGeometryOfFiniteArea Γ hf).short L ↔
      (Classes.representative Γ c).period ≤ L :=
  (primitiveGeometryOfFiniteArea Γ hf).mem_short L c

end WP.Geometry.HyperbolicModel.ActualSurface
