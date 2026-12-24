import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.TreeIncidence
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The quotient path distance and the unrenormalized sum of the same ideal
triangle areas. The regularity data below concern these fixed formulas only. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace WP.V5.Brownian.BC.Geometry


abbrev RawPoint (c : Code) := Vertex c × Triangle

/-- The tree-edge gluings reverse oriented arc length and match decoration
midpoints. At every actual leaf, the two vertical sides are identified by
the literal translation, side 1(t)↔side 2(−t). -/
def GluePair (c : Code) (x y : RawPoint c) : Prop :=
  (∃ (v w : Vertex c) (j k : Fin 3) (t : ℝ), AdjacentSides c v j w k ∧
    x = (v, triangleSide j t) ∧
    y = (w, triangleSide k (vertexCentre c v j + vertexCentre c w k - t))) ∨
  (∃ (v : Vertex c) (t : ℝ), IsLeaf c v ∧
    x = (v, triangleSide 1 t) ∧ y = (v, triangleSide 2 (-t)))

open Classical in
def linkCost (c : Code) (x y : RawPoint c) : ℝ≥0∞ :=
  if GluePair c x y ∨ GluePair c y x then 0
  else if x.1 = y.1 then edist (x.2.val) (y.2.val) else ∞

open Classical in
/-- All finite chains of within-piece geodesic segments and zero-cost edge
identifications, with both endpoints fixed. This is an extended-valued infimum
before connectedness/regularity is invoked. -/
def chainEDistance (c : Code) (x y : RawPoint c) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ p : Fin (n+1) → RawPoint c,
    if p 0 = x ∧ p ⟨n, by omega⟩ = y then
      ∑ i : Fin n, linkCost c (p i.castSucc) (p i.succ) else ∞

def chainDistance (c : Code) (x y : RawPoint c) : ℝ :=
  (chainEDistance c x y).toReal

/-- Ordinary gluing/chain-metric obligations for the actual fixed pieces.
No WP, random-prefix, rerooting, coupling, or limit statement is a field. -/
structure ChainMetricRegularity (c : Code) : Prop where
  finite : ∀ x y, chainEDistance c x y ≠ ∞
  self : ∀ x, chainDistance c x x = 0
  symm : ∀ x y, chainDistance c x y = chainDistance c y x
  triangle : ∀ x y z, chainDistance c x z ≤ chainDistance c x y + chainDistance c y z

def chainPremetric (c : Code) (h : ChainMetricRegularity c) : PseudoMetricSpace (RawPoint c) where
  dist := chainDistance c
  dist_self := h.self
  dist_comm := h.symm
  dist_triangle := h.triangle

def GluedSurface (c : Code) (h : ChainMetricRegularity c) :=
  @SeparationQuotient (RawPoint c) (chainPremetric c h).toUniformSpace.toTopologicalSpace

instance (c : Code) (h : ChainMetricRegularity c) : MetricSpace (GluedSurface c h) :=
  @SeparationQuotient.instMetricSpace (RawPoint c) (chainPremetric c h)
instance (c : Code) (h : ChainMetricRegularity c) : MeasurableSpace (GluedSurface c h) :=
  borel (GluedSurface c h)
instance (c : Code) (h : ChainMetricRegularity c) : BorelSpace (GluedSurface c h) := ⟨rfl⟩

def glueProjection (c : Code) (h : ChainMetricRegularity c) : RawPoint c → GluedSurface c h :=
  @SeparationQuotient.mk (RawPoint c) (chainPremetric c h).toUniformSpace.toTopologicalSpace

def pieceMap (c : Code) (h : ChainMetricRegularity c) (v : Vertex c) : Triangle → GluedSurface c h :=
  fun z => glueProjection c h (v,z)

/-- Physical area, with every triangle included once; boundary overlaps have
zero H² area. This is neither a freely chosen measure nor a normalized one. -/
def gluedArea (c : Code) (h : ChainMetricRegularity c) : Measure (GluedSurface c h) :=
  Measure.sum (fun v : Vertex c => triangleArea.map (pieceMap c h v))

/-- The leaf-rooted BC point is the midpoint of the incoming loop relative
to its two endpoint origin decorations, hence side-0 coordinate zero in the
implicit incoming leaf triangle. It is not the actual puncture. -/
def rootPoint (c : Code) (h : ChainMetricRegularity c) : GluedSurface c h :=
  pieceMap c h (rootVertex c) (triangleSide 0 0)

def areaRootLaw (c : Code) (h : ChainMetricRegularity c) : Measure (GluedSurface c h) :=
  (gluedArea c h univ)⁻¹ • gluedArea c h

/-- Completion/properness/local finiteness is NOT assumed for all raw infinite
trajectories. The published random a.s. scope is imposed by a later Source. -/
structure RegularGluing (c : Code) where
  metric : ChainMetricRegularity c
  pieces_continuous : ∀ v, Continuous (pieceMap c metric v)
  proper : ProperSpace (GluedSurface c metric)
  locallyFinite : IsLocallyFiniteMeasure (gluedArea c metric)

def RegularGluing.pointedMeasured {c : Code} (R : RegularGluing c) :
    WP.V5.MeasuredGeometry.ProperPointedMeasured where
  Carrier := GluedSurface c R.metric
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := rootPoint c R.metric
  measure := gluedArea c R.metric
  proper := R.proper
  locallyFinite := R.locallyFinite

end WP.V5.Brownian.BC.Geometry
