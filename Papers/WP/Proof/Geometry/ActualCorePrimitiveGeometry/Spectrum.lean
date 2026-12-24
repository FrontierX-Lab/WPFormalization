import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.DoubleArea
import Papers.WP.Proof.Geometry.ActualEvenPrimitiveLengthTrace
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveSpectrum

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreCatalogue
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)

include C hi hc hconv hgeo o ho hf in
/-- The full native length-defined primitive spectrum is finite, including
boundary classes, by the proved genuine double and its injective class map. -/
theorem finite_short_classes (L : ℝ) :
    Set.Finite {c : Classes.Primitive Γ | Classes.length Γ c ≤ L} := by
  let E := wallEvenSL Γ C o ho
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  apply Set.Finite.of_injOn (f := promotePrimitiveClass Γ C hi hc hconv hgeo o ho)
    (t := {c : Classes.Primitive E | Classes.length E c ≤ L})
  · intro c hcL
    change Classes.length E (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c) ≤ L
    rwa [promotePrimitiveClass_length]
  · exact (promotePrimitiveClass_injective Γ C hi hc hconv hgeo o ho).injOn
  · exact ActualSurface.finite_short_classes_of_finite_area E
      (even_finite_area Γ C hi hc hconv hgeo o ho hf) L

/-- The exact finite list is constructed from its proved finite set. -/
def shortClasses (L : ℝ) : Finset (Classes.Primitive Γ) :=
  (finite_short_classes Γ C hi hc hconv hgeo o ho hf L).toFinset

theorem mem_shortClasses (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ shortClasses Γ C hi hc hconv hgeo o ho hf L ↔ Classes.length Γ c ≤ L :=
  Set.Finite.mem_toFinset _

end WP.V5.Stage1.CoreCatalogue
