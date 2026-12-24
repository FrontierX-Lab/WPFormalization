import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Spectrum
import Papers.WP.Proof.Geometry.ConvexDomainPrimitiveClasses
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreCatalogue
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
  (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)

/-- All nine original fields on the SAME finite-area convex-domain quotient,
with its complete native primitive classes and exact finite short lists. -/
def primitiveGeometry : PrimitiveGeometry (quotientSurface Γ C hi hc hconv hI hgeo hf) where
  Primitive := Classes.Primitive Γ
  representative := ConvexDomain.representative Γ C hi hc hconv (hI.mono interior_subset)
  classOf := ConvexDomain.classOf Γ C
  class_representative := ConvexDomain.class_representative Γ C hi hc hconv (hI.mono interior_subset)
  class_eq_iff := ConvexDomain.class_eq_iff Γ C
  period_class := ConvexDomain.period_class Γ C hi hc hconv (hI.mono interior_subset)
  trace_class := ConvexDomain.trace_class Γ C hi hc hconv (hI.mono interior_subset) (basePoint C hI)
  short := shortClasses Γ C hi hc hconv hgeo hI.choose hI.choose_spec hf
  mem_short := mem_shortClasses Γ C hi hc hconv hgeo hI.choose hI.choose_spec hf

@[simp] theorem primitiveGeometry_primitive :
    (primitiveGeometry Γ C hi hc hconv hI hgeo hf).Primitive = Classes.Primitive Γ := rfl

@[simp] theorem primitiveGeometry_axis (c : Classes.Primitive Γ) :
    ((primitiveGeometry Γ C hi hc hconv hI hgeo hf).representative c).axis =
      (Classes.representative Γ c).axis := rfl

@[simp] theorem primitiveGeometry_period (c : Classes.Primitive Γ) :
    (primitiveGeometry Γ C hi hc hconv hI hgeo hf).length c = Classes.length Γ c := rfl

theorem primitiveGeometry_trace (c : Classes.Primitive Γ) :
    Subtype.val '' (primitiveGeometry Γ C hi hc hconv hI hgeo hf).trace c = Classes.trace Γ c :=
  ConvexDomain.representative_trace Γ C hi hc hconv (hI.mono interior_subset) (basePoint C hI) c

theorem primitiveGeometry_mem_short (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ (primitiveGeometry Γ C hi hc hconv hI hgeo hf).short L ↔ Classes.length Γ c ≤ L :=
  mem_shortClasses Γ C hi hc hconv hgeo hI.choose hI.choose_spec hf L c

end WP.V5.Stage1.CoreCatalogue
