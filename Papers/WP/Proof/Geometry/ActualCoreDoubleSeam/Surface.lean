import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Group
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.DoubleArea
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hB : IsCompact (boundary Γ C))
  (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
local notation "E" => wallEvenSL Γ C o ho
local notation "F" => seamClasses Γ C hi hc hconv hgeo o ho hB

/-- A genuine actual finite-cut surface built from the physical seam in
the actual even double. Only finite CORE area is assumed. -/
def cutSurface : QuotientSurface :=
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  FiniteCut.finiteCutQuotientSurface E
    (CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf) F
    (seamClasses_simple Γ C hi hc hconv hgeo o ho hB)
    (seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB) o
    (interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho)

/-- Equality of the FULL original surface records, including actual quotient
points, metric, area, deck action and total projection, follows from the
proved literal matrix-group and closed-domain equalities. -/
theorem cutSurface_eq : cutSurface Γ C hi hc hconv hgeo o ho hB hf =
    quotientSurface Γ C hi hc hconv ⟨o, ho⟩ hgeo hf := by
  unfold cutSurface FiniteCut.finiteCutQuotientSurface
  simp only [pieceGroup_eq Γ C hi hc hconv hgeo o ho hB,
    pieceDomain_eq Γ C hi hc hconv hgeo o ho hB]

end WP.V5.Stage1.CoreDoubleSeam
