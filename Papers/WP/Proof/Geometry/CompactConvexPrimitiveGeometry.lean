import Papers.WP.Proof.Geometry.CompactConvexPrimitiveSpectrum

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
variable (hQ : IsCompact (imageDomain Γ C))

/-- The same actual domain quotient; its finite-area proof is supplied by compact Q. -/
def compactQuotientSurface : QuotientSurface :=
  quotientSurface Γ C hInv hc hconv hI hgeo (area_finite_of_compact_image Γ C hQ)

/-- All nine original fields, on the same actual compact convex quotient and original class set. -/
def primitiveGeometryOfCompactDomain :
    PrimitiveGeometry (compactQuotientSurface Γ C hInv hc hconv hI hgeo hQ) where
  Primitive := Classes.Primitive Γ
  representative := representative Γ C hInv hc hconv (hI.mono interior_subset)
  classOf := classOf Γ C
  class_representative := class_representative Γ C hInv hc hconv (hI.mono interior_subset)
  class_eq_iff := class_eq_iff Γ C
  period_class := period_class Γ C hInv hc hconv (hI.mono interior_subset)
  trace_class := trace_class Γ C hInv hc hconv (hI.mono interior_subset) (basePoint C hI)
  short := compactShortClasses Γ C hQ
  mem_short := mem_compactShortClasses Γ C hInv hc hconv (hI.mono interior_subset) hQ

@[simp] theorem compactPrimitiveGeometry_primitive :
    (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).Primitive =
      Classes.Primitive Γ := rfl

@[simp] theorem compactPrimitiveGeometry_classOf (u : PrimitiveAxis (DeckGroup Γ) C) :
    (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).classOf u =
      Classes.classOf Γ (forgetAxis Γ C u) := rfl

@[simp] theorem compactPrimitiveGeometry_axis (c : Classes.Primitive Γ) :
    ((primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).representative c).axis =
      (Classes.representative Γ c).axis := rfl

@[simp] theorem compactPrimitiveGeometry_length (c : Classes.Primitive Γ) :
    (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).length c =
      Classes.length Γ c := rfl

lemma compactPrimitiveGeometry_trace (c : Classes.Primitive Γ) :
    Subtype.val '' (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).trace c =
      Classes.trace Γ c :=
  representative_trace Γ C hInv hc hconv (hI.mono interior_subset) (basePoint C hI) c

@[simp] theorem compactPrimitiveGeometry_short (L : ℝ) :
    (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).short L =
      FreeLoops.localShortClasses Γ (imageDomain Γ C) hQ L := rfl

lemma compactPrimitiveGeometry_mem_short (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).short L ↔
      (Classes.representative Γ c).period ≤ L :=
  mem_compactShortClasses Γ C hInv hc hconv (hI.mono interior_subset) hQ L c

/-- In the ordinary trivial-group branch the produced class type is empty, not assumed nonempty. -/
lemma compactPrimitiveGeometry_isEmpty [Subsingleton Γ] :
    IsEmpty (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).Primitive :=
  classes_isEmpty_of_subsingleton Γ

lemma compactPrimitiveGeometry_short_empty [Subsingleton Γ] (L : ℝ) :
    (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).short L = ∅ :=
  compactShortClasses_empty_of_subsingleton Γ C hQ L

end WP.Geometry.HyperbolicModel.ConvexDomain
