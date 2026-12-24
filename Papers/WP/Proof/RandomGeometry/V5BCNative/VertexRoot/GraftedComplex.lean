import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.QMarkLaw

/-! The literal vertex-rooted blob/star triangle complex. Black port stubs
and all descendants' artificial incoming leaves are removed. Only the actual
red vertices supply hyperbolic triangles, distance segments and area. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

structure GraftedData where
  patch : PatchShape
  angles : Coordinates patch.shape
  mark : PatchRootMark patch
  children : BlackPort patch → Code

def finiteGraftedData (d : FiniteForestSeed) : GraftedData :=
  ⟨d.1,d.2.1.1,d.2.1.2,fun j => finiteChildCode (d.2.2 j)⟩

open Classical in
def infiniteGraftedData (d : InfiniteStarSeed) : GraftedData :=
  ⟨d.1,d.2.1.1,d.2.1.2,fun j =>
    if h : j = d.2.2.1 then infiniteChildCode d.2.2.2.2
    else finiteChildCode (d.2.2.2.1 ⟨j,h⟩)⟩

abbrev RealChildVertex (c : Code) := {v : Vertex c // v.val ≠ none}
abbrev GraftVertex (g : GraftedData) :=
  InteriorIndex g.patch ⊕ (Σ j : BlackPort g.patch, RealChildVertex (g.children j))
abbrev GraftRawPoint (g : GraftedData) := GraftVertex g × Triangle

def patchCode (g : GraftedData) : Code := .inl ⟨g.patch.shape,g.angles⟩
def patchVertex (g : GraftedData) (i : InteriorIndex g.patch) : Vertex (patchCode g) :=
  interiorGeometricVertex g.patch g.angles i

def blackStub (g : GraftedData) (j : BlackPort g.patch) : Vertex (patchCode g) :=
  vertexIndexEquiv ⟨g.patch.shape,g.angles⟩ (vertexPartitionEquiv g.patch.shape (Sum.inr j.val))

def firstChildVertex (g : GraftedData) (j : BlackPort g.patch) : RealChildVertex (g.children j) :=
  ⟨addressVertex (g.children j) [] (by trivial), by intro h; cases h⟩

/-- Original patch pairings restricted to REAL interior triangles. In
particular a removed black port has no folded leaf triangle here. -/
def patchPair (g : GraftedData) (x y : GraftRawPoint g) : Prop :=
  ∃ (i j : InteriorIndex g.patch) (z w : Triangle),
    x = (Sum.inl i,z) ∧ y = (Sum.inl j,w) ∧
      GluePair (patchCode g) (patchVertex g i,z) (patchVertex g j,w)

/-- Original child pairings with the artificial incoming root leaf removed.
This removal is a carrier restriction, not an asymptotically discarded area. -/
def childPair (g : GraftedData) (x y : GraftRawPoint g) : Prop :=
  ∃ (j : BlackPort g.patch) (v w : RealChildVertex (g.children j)) (z u : Triangle),
    x = (Sum.inr ⟨j,v⟩,z) ∧ y = (Sum.inr ⟨j,w⟩,u) ∧
      GluePair (g.children j) (v.val,z) (w.val,u)

/-- Attach each actual black boundary side to that child's first real
triangle. The child lambda scale matches the boundary lambda, and the proved
common-scale invariance leaves precisely these side-centre formulas. -/
def graftPair (g : GraftedData) (x y : GraftRawPoint g) : Prop :=
  ∃ (j : BlackPort g.patch) (i : InteriorIndex g.patch) (k : Fin 3) (t : ℝ),
    Paired (patchCode g) (patchVertex g i) k (blackStub g j) 0 ∧
    x = (Sum.inl i,triangleSide k t) ∧
    y = (Sum.inr ⟨j,firstChildVertex g j⟩,
      triangleSide 0 (vertexCentre (patchCode g) (patchVertex g i) k +
        vertexCentre (g.children j) (firstChildVertex g j).val 0 - t))

def graftedGluePair (g : GraftedData) (x y : GraftRawPoint g) : Prop :=
  patchPair g x y ∨ childPair g x y ∨ graftPair g x y

open Classical in
def graftedLinkCost (g : GraftedData) (x y : GraftRawPoint g) : ℝ≥0∞ :=
  if graftedGluePair g x y ∨ graftedGluePair g y x then 0
  else if x.1 = y.1 then edist x.2.val y.2.val else ∞

open Classical in
def graftedChainEDistance (g : GraftedData) (x y : GraftRawPoint g) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ p : Fin (n+1) → GraftRawPoint g,
    if p 0 = x ∧ p ⟨n, by omega⟩ = y then
      ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) else ∞

def graftedChainDistance (g : GraftedData) (x y : GraftRawPoint g) : ℝ :=
  (graftedChainEDistance g x y).toReal

/-- Ordinary regularity of this FIXED chain formula. No arbitrary metric,
area, WP law, root likelihood, coupling or limit is a field. No inhabitant
or a.s. infinite regularity claim is provided by declaring the structure. -/
structure GraftMetricRegularity (g : GraftedData) : Prop where
  finite : ∀ x y, graftedChainEDistance g x y ≠ ∞
  self : ∀ x, graftedChainDistance g x x = 0
  symm : ∀ x y, graftedChainDistance g x y = graftedChainDistance g y x
  triangle : ∀ x y z, graftedChainDistance g x z ≤
    graftedChainDistance g x y + graftedChainDistance g y z

abbrev graftPremetric (g : GraftedData) (h : GraftMetricRegularity g) :
    PseudoMetricSpace (GraftRawPoint g) where
  dist := graftedChainDistance g
  dist_self := h.self
  dist_comm := h.symm
  dist_triangle := h.triangle

def GraftedSurface (g : GraftedData) (h : GraftMetricRegularity g) :=
  @SeparationQuotient (GraftRawPoint g) (graftPremetric g h).toUniformSpace.toTopologicalSpace

instance (g : GraftedData) (h : GraftMetricRegularity g) : MetricSpace (GraftedSurface g h) :=
  @SeparationQuotient.instMetricSpace (GraftRawPoint g) (graftPremetric g h)
instance (g : GraftedData) (h : GraftMetricRegularity g) : MeasurableSpace (GraftedSurface g h) :=
  borel (GraftedSurface g h)
instance (g : GraftedData) (h : GraftMetricRegularity g) : BorelSpace (GraftedSurface g h) := ⟨rfl⟩

def graftProjection (g : GraftedData) (h : GraftMetricRegularity g) :
    GraftRawPoint g → GraftedSurface g h :=
  @SeparationQuotient.mk (GraftRawPoint g) (graftPremetric g h).toUniformSpace.toTopologicalSpace

def graftPiece (g : GraftedData) (h : GraftMetricRegularity g) (v : GraftVertex g) :
    Triangle → GraftedSurface g h := fun z => graftProjection g h (v,z)

def graftedArea (g : GraftedData) (h : GraftMetricRegularity g) : Measure (GraftedSurface g h) :=
  Measure.sum (fun v : GraftVertex g => triangleArea.map (graftPiece g h v))

/-- The area point is the stored H² point in the stored selected REAL patch
triangle, and the selected vertex may be cubic. -/
def graftedAreaRoot (g : GraftedData) (h : GraftMetricRegularity g) : GraftedSurface g h :=
  graftPiece g h (Sum.inl g.mark.1) g.mark.2.2

end WP.V5.Brownian.BC.VertexRoot
