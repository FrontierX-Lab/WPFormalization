import Papers.WP.Proof.Geometry.ActualFiniteCutShortSpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- All nine original PrimitiveGeometry fields on the same genuine finite-cut surface,
including the exact entire short spectrum. No short/count/interface input is added. -/
def primitiveGeometryOfFiniteCut :
    PrimitiveGeometry (finiteCutQuotientSurface Δ hf F hs hd z hz) where
  Primitive := Classes.Primitive (pieceGroup Δ F z)
  representative := finiteCutAxis Δ hf F hs hd z hz
  classOf := finiteCutClassOf Δ hf F hs hd z hz
  class_representative := finiteCutClassOf_representative Δ hf F hs hd z hz
  class_eq_iff := finiteCutClassOf_eq_iff Δ hf F hs hd z hz
  period_class := finiteCut_period_class Δ hf F hs hd z hz
  trace_class := finiteCut_trace_class Δ hf F hs hd z hz
  short := finiteCutShortClasses Δ hf F hs hd z hz
  mem_short := mem_finiteCutShortClasses Δ hf F hs hd z hz

lemma finiteCutPrimitiveGeometry_primitive :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).Primitive =
      Classes.Primitive (pieceGroup Δ F z) := rfl

lemma finiteCutPrimitiveGeometry_representative (c : Classes.Primitive (pieceGroup Δ F z)) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).representative c =
      finiteCutAxis Δ hf F hs hd z hz c := rfl

lemma finiteCutPrimitiveGeometry_classOf
    (u : PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).classOf u =
      finiteCutClassOf Δ hf F hs hd z hz u := rfl

lemma finiteCutPrimitiveGeometry_length (c : Classes.Primitive (pieceGroup Δ F z)) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).length c =
      Classes.length (pieceGroup Δ F z) c := rfl

lemma finiteCutPrimitiveGeometry_trace (c : Classes.Primitive (pieceGroup Δ F z)) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).trace c =
      finiteCutTrace Δ hf F hs hd z hz c := rfl

lemma finiteCutPrimitiveGeometry_trace_values (c : Classes.Primitive (pieceGroup Δ F z)) :
    Subtype.val '' (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).trace c =
      Classes.trace (pieceGroup Δ F z) c := finiteCutTrace_values Δ hf F hs hd z hz c

lemma finiteCutPrimitiveGeometry_ambient_trace (c : Classes.Primitive (pieceGroup Δ F z)) :
    closedPieceAmbientMap Δ F z '' (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).trace c =
      OrbitSurface.projection Δ '' range (Classes.representative (pieceGroup Δ F z) c).axis :=
  finiteCutTrace_ambient Δ hf F hs hd z hz c

lemma finiteCutPrimitiveGeometry_short (L : ℝ) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).short L =
      finiteCutShortClasses Δ hf F hs hd z hz L := rfl

/-- Exact membership for every real cutoff, not a substituted recursive or uniform count model. -/
theorem finiteCutPrimitiveGeometry_mem_short (L : ℝ) (c : Classes.Primitive (pieceGroup Δ F z)) :
    c ∈ (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).short L ↔
      (Classes.representative (pieceGroup Δ F z) c).period ≤ L :=
  mem_finiteCutShortClasses Δ hf F hs hd z hz L c

/-- Original boundary lengths belong to this same full Geometry, including the two-side case. -/
theorem finiteCutPrimitiveGeometry_boundary_length (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).length
      (originalBoundaryPrimitive Δ F hs hd z hz c hcF γ hL) = Classes.length Δ c :=
  originalBoundaryPrimitive_length Δ hf F hs hd z hz c hcF γ hL

/-- Original translated boundary traces belong to the same Q and full Geometry. -/
theorem finiteCutPrimitiveGeometry_boundary_trace (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    (primitiveGeometryOfFiniteCut Δ hf F hs hd z hz).trace
      (originalBoundaryPrimitive Δ F hs hd z hz c hcF γ hL) =
        (finiteCutQuotientSurface Δ hf F hs hd z hz).project '' range (cutLiftAxis Δ c γ) :=
  originalBoundaryPrimitive_trace Δ hf F hs hd z hz c hcF γ hL

end WP.Geometry.HyperbolicModel.FiniteCut
