import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalDoubling
import Papers.WP.Proof.Topology.ActualFiniteCutPhysicalPrimitiveBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hB : IsCompact (boundary Γ C))
  (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
local notation "E" => wallEvenSL Γ C o ho
local notation "F" => seamClasses Γ C hi hc hconv hgeo o ho hB
local notation "hO" => interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB ho
local notation "hS" => seamClasses_simple Γ C hi hc hconv hgeo o ho hB
local notation "hD" => seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB
local notation "hE" => CoreCatalogue.even_finite_area Γ C hi hc hconv hgeo o ho hf

/-- The original complete BorderedGeometry is constructed from the actual
finite seam, retaining its actual geometric genus and both genuine end catalogues. -/
def borderedGeometry : BorderedGeometry.{0, 0} :=
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  FiniteCut.OriginalBD.borderedGeometry E F o hO hE hS hD

/-- A genuine double on the SAME original core model. -/
def doublingClassics : DoublingClassics (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf) :=
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  FiniteCut.OriginalBD.doublingClassics E F o hO hE hS hD

/-- All actual physical boundary components, not an arbitrary labelled list. -/
def boundaryRealization : BoundaryRealization (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf) :=
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  FiniteCut.IntrinsicBoundary.boundaryRealization E F o hO hE hS hD

theorem borderedGeometry_surface : (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf).surface =
    quotientSurface Γ C hi hc hconv ⟨o, ho⟩ hgeo hf :=
  cutSurface_eq Γ C hi hc hconv hgeo o ho hB hf

/-- Literal deck classes count the cusp ends of this SAME core. -/
theorem borderedGeometry_cusps : (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf).cusps =
    Nat.card (ParabolicCuspClass Γ) := by
  change Nat.card (ParabolicCuspClass (FiniteCut.pieceGroup E F o)) = _
  rw [pieceGroup_eq Γ C hi hc hconv hgeo o ho hB]

/-- Literal connected components of the actual projected frontier count
its physical boundary components. -/
theorem borderedGeometry_boundaries : (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf).boundaries =
    Nat.card (ConnectedComponents (boundary Γ C)) := by
  change Nat.card (ConnectedComponents
    (boundary (FiniteCut.pieceGroup E F o) (FiniteCut.pieceDomain E F o))) = _
  rw [pieceGroup_eq Γ C hi hc hconv hgeo o ho hB,
    pieceDomain_eq Γ C hi hc hconv hgeo o ho hB]

/-- The full B, D and physical-boundary records exist jointly with the
proved literal original core surface and actual cusp/boundary dictionaries.
No ambient support, perimeter or statistical conclusion is assumed. -/
theorem exists_same_core_models :
    ∃ B : BorderedGeometry.{0, 0}, ∃ D : DoublingClassics B, ∃ R : BoundaryRealization B,
      B.surface = quotientSurface Γ C hi hc hconv ⟨o, ho⟩ hgeo hf ∧
      B.cusps = Nat.card (ParabolicCuspClass Γ) ∧
      B.boundaries = Nat.card (ConnectedComponents (boundary Γ C)) ∧
      HEq D (doublingClassics Γ C hi hc hconv hgeo o ho hB hf) ∧
      HEq R (boundaryRealization Γ C hi hc hconv hgeo o ho hB hf) := by
  exact ⟨borderedGeometry Γ C hi hc hconv hgeo o ho hB hf,
    doublingClassics Γ C hi hc hconv hgeo o ho hB hf,
    boundaryRealization Γ C hi hc hconv hgeo o ho hB hf,
    borderedGeometry_surface Γ C hi hc hconv hgeo o ho hB hf,
    borderedGeometry_cusps Γ C hi hc hconv hgeo o ho hB hf,
    borderedGeometry_boundaries Γ C hi hc hconv hgeo o ho hB hf, HEq.rfl, HEq.rfl⟩

end WP.V5.Stage1.CoreDoubleSeam
