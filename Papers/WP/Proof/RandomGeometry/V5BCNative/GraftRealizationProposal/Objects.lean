import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.Orbit

/-! UNINHABITED ordinary geometric dictionary for the EXISTING literal full
vertex-rooted graft. No arbitrary decoder, metric, measure, source-q/Palm law,
Borel selection, coupling, ball limit or Brownian conclusion is a field. -/
noncomputable section
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftRealizationProposal
open Common VertexRoot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- Normal regularity concerns ONLY the existing complete finite-chain
formula and existing unnormalized triangle-area sum. No inhabitant asserted. -/
structure GraftRegularGluing (g : GraftedData) where
  metric : GraftMetricRegularity g
  pieces_continuous : ∀ v,Continuous (graftPiece g metric v)
  proper : ProperSpace (GraftedSurface g metric)
  locallyFinite : IsLocallyFiniteMeasure (graftedArea g metric)

/-- Normalize only the global PSL frame of the SAME stored marked triangle.
All tree edges and leaf folds remain literal, including both port directions. -/
structure GraftDevelopingAtlas (g : GraftedData) where
  chart : GraftVertex g → PSL2
  root_chart : chart (Sum.inl g.mark.1)=1
  edge_match : ∀ (v u : GraftVertex g) (j k : Fin 3) (s : ℝ),
    graftPaired g v j u k →
    chart v • sidePoint j s=chart u • sidePoint k (graftCentre g v j+graftCentre g u k-s)

def graftFoldGenerator {g : GraftedData} (D : GraftDevelopingAtlas g) (v : GraftVertex g) : PSL2 :=
  D.chart v*leafTranslation*(D.chart v)⁻¹

/-- ALGEBRAIC generated subgroup, NOT topological subgroup closure. -/
def graftHolonomyGroup {g : GraftedData} (D : GraftDevelopingAtlas g) : Subgroup PSL2 :=
  Subgroup.closure {a | ∃ v : GraftVertex g,graftLeaf g v ∧ a=graftFoldGenerator D v}

structure GraftHolonomyRegularity {g : GraftedData} (D : GraftDevelopingAtlas g) : Prop where
  closed : IsClosed (graftHolonomyGroup D : Set PSL2)
  discrete : DiscreteTopology (graftHolonomyGroup D)
  torsionFree : WP.V5.Local.TorsionFree (graftHolonomyGroup D)

def actualGraftGroup {g : GraftedData} (D : GraftDevelopingAtlas g) (H : GraftHolonomyRegularity D) : SurfaceGroup :=
  ⟨⟨{toSubgroup := graftHolonomyGroup D,isClosed' := H.closed}⟩,H.discrete,H.torsionFree⟩

/-- Exact normal developing/covering dictionary for this SAME fixed raw
complex. It provides no existence, source law or source/graft identification. -/
structure GraftDevelopingRealization (g : GraftedData) where
  regular : GraftRegularGluing g
  atlas : GraftDevelopingAtlas g
  holonomy : GraftHolonomyRegularity atlas
  orbitGeometry : QuotientGeometrySpecification (actualGraftGroup atlas holonomy)
  isometry : letI := metricSpaceFromSpecification (actualGraftGroup atlas holonomy) orbitGeometry
    GraftedSurface g regular.metric ≃ᵢ OrbitSurface (actualGraftGroup atlas holonomy)
  onPieces : ∀ (v : GraftVertex g) (z : Triangle),isometry (graftPiece g regular.metric v z)=
    projection (actualGraftGroup atlas holonomy) (atlas.chart v • z.val)
  area_preserving : MeasurePreserving isometry (graftedArea g regular.metric)
    (WP.V5.Local.Representation.area (actualGraftGroup atlas holonomy))

end WP.V5.Brownian.BC.GraftRealizationProposal
