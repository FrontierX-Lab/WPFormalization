import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPhysicalLeafSlots
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRedChartClass

/-! The angular chart count carries precisely the actual marked vertex.
The corner and the independent triangle sample are already accounted
for by the original mark kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

abbrev ForestVertexGeometry :=
  Σ p : PatchShape, (Coordinates p.shape × InteriorIndex p) × FiniteChildren p

def forestVertexGeometry (d : FiniteForestSeed) : ForestVertexGeometry :=
  ⟨d.1,⟨d.2.1.1,d.2.1.2.1⟩,d.2.2⟩

def forestVertexGeometryLift (d : ForestVertexGeometry) (z : Triangle) : FiniteForestSeed :=
  ⟨d.1,⟨d.2.1.1,⟨d.2.1.2,⟨0,interiorDegree_pos _ _⟩,z⟩⟩,d.2.2⟩

/-- A genuine change of the chart's initial patch slot is invertible on
the original angles, actual marked vertex and all complete children. -/
def successorForestVertexGeometry : ForestVertexGeometry ≃ ForestVertexGeometry :=
  Equiv.sigmaCongr successorPatchEquiv (fun p =>
    (((successorCoordinates p.shape).toEquiv.prodCongr (successorInteriorIndex p)).prodCongr
      (successorForestChildren p).toEquiv))

theorem successorForestVertexGeometry_read (d : FiniteForestSeed) :
    successorForestVertexGeometry (forestVertexGeometry d) =
      forestVertexGeometry (successorFiniteForest d) := rfl

abbrev RootedForestVertexGeometry (z : Triangle) :=
  Σ d : ForestVertexGeometry, Fin ((fullForestTree (forestVertexGeometryLift d z)).1.numLeaves + 1)

set_option maxHeartbeats 1400000 in
-- The full assembled shape unfolds over the transported dependent children.
/-- The same cyclic operation is invertible when retaining the exact
physical root leaf in the assembled forest. -/
def successorRootedForestVertexGeometry (z : Triangle) :
    RootedForestVertexGeometry z ≃ RootedForestVertexGeometry z := by
  refine Equiv.sigmaCongr successorForestVertexGeometry ?_
  intro d
  let f := forestVertexGeometryLift d z
  change Fin ((fullForestTree f).1.numLeaves + 1) ≃
    Fin ((fullForestTree (successorFiniteForest f)).1.numLeaves + 1)
  exact successorPhysicalLeafRank f

end WP.V5.Brownian.BC.FiniteForestCoding
