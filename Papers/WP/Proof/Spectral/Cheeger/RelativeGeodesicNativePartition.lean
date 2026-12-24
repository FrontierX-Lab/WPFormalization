import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReduction
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalRatio
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

/-! Step 5 on the actual bordered piece. The graph comparison is proved
separately from the realization of the graph and its coarsenings. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.EndpointCuts

/-- An actual candidate in the source's internal common-boundary infimum. -/
structure InternalCommonBoundaryWitness {B : BorderedGeometry.{0, 0}}
    (Q : IntrinsicPiece B) where
  size : ℕ
  nonempty : 0 < size
  curve : Fin size → Q.model.curves.Primitive
  simple : ∀ e, SimpleTrace Q.model (curve e)
  disjoint : ∀ e j, e ≠ j → Disjoint (Q.model.curves.trace (curve e))
    (Q.model.curves.trace (curve j))
  internal : ∀ e, Q.model.curves.trace (curve e) ⊆ intrinsicInterior Q.model
  twoSides : Nat.card (ConnectedComponents (internalPruningComplement Q curve)) = 2
  common : ∀ e c, Q.model.curves.trace (curve e) ⊆ frontier (internalPruningSide Q curve c)

namespace InternalCommonBoundaryWitness

variable {B : BorderedGeometry.{0, 0}} {Q : IntrinsicPiece B}

def length (W : InternalCommonBoundaryWitness Q) : ℝ :=
  ∑ e, Q.model.curves.length (W.curve e)

def area (W : InternalCommonBoundaryWitness Q) : ℝ≥0∞ :=
  ⨅ c, Q.model.surface.area (internalPruningSide Q W.curve c)

theorem infimum_le_ratio (W : InternalCommonBoundaryWitness Q) :
    internalCommonBoundaryInfimum Q ≤ ENNReal.ofReal W.length / W.area :=
  sInf_le ⟨W.size, W.nonempty, W.curve, W.simple, W.disjoint,
    W.internal, W.twoSides, W.common, rfl⟩

theorem threshold_mul_area_le_length (W : InternalCommonBoundaryWitness Q)
    {h : ℝ} (hh : 0 ≤ h) (hH : ENNReal.ofReal h ≤ internalCommonBoundaryInfimum Q) :
    h * W.area.toReal ≤ W.length := by
  have hW : 0 ≤ W.length :=
    Finset.sum_nonneg fun e _ => (Q.model.curves.representative (W.curve e)).period_pos.le
  by_cases hzero : W.area = 0
  · simp [hzero, hW]
  by_cases ha : W.area = ⊤
  · simp [ha, hW]
  have hmul : ENNReal.ofReal h * W.area ≤ ENNReal.ofReal W.length :=
    (ENNReal.le_div_iff_mul_le (Or.inl hzero) (Or.inl ha)).mp
      (hH.trans W.infimum_le_ratio)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmul
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal hW] using this

end InternalCommonBoundaryWitness

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "μ" => canonicalArea Γ C
local notation "Q" => IntrinsicBoundary.intrinsicPiece Δ F z hz hf hs hd

/-- The internal infimum on this very same canonical piece. -/
abbrev nativeInternalInfimum : ℝ≥0∞ := internalCommonBoundaryInfimum Q

/-- A vertex of the dual graph is an actual complementary component. -/
def geodesicComplementRegion (D : Set X)
    (c : ConnectedComponents ((frontier D)ᶜ : Set X)) : Set X :=
  Subtype.val '' {p | ConnectedComponents.mk p = c}

/-- The geometric data needed to apply the verified weighted-graph proof.
Connected coarsenings are labeled by their original crossing geodesics
and carry the same vertex mass on their smaller side. -/
structure NativeGeodesicPartitionGraph {D : Set X}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) where
  cusps : ℕ
  edges : ℕ
  graph : MulticurveCutData cusps edges
  connected : graph.ConnectedWithin Finset.univ
  vertex : Fin graph.components ≃ ConnectedComponents ((frontier D)ᶜ : Set X)
  edge : Fin edges ≃ P.family
  incident : ∀ e j, (∃ k : Fin 2, graph.edgeVertex (e, k) = j) ↔
    finiteCutTrace Δ hf F hs hd z hz (edge e).val ⊆
      frontier (geodesicComplementRegion Δ F z D (vertex j))
  smallerBlock : Finset (Fin graph.components)
  smallerSide : (⋃ j ∈ smallerBlock, geodesicComplementRegion Δ F z D (vertex j)) = D ∨
    (⋃ j ∈ smallerBlock, geodesicComplementRegion Δ F z D (vertex j)) = interior Dᶜ
  vertex_pos : ∀ j, 0 < Measure.real μ (geodesicComplementRegion Δ F z D (vertex j))
  totalMass : vertexMass graph (fun j => Measure.real μ (geodesicComplementRegion Δ F z D (vertex j)))
    Finset.univ = Measure.real μ univ
  smallerMass : vertexMass graph (fun j => Measure.real μ (geodesicComplementRegion Δ F z D (vertex j)))
    smallerBlock = smallerSideArea Γ C D
  realizeCoarsening : ∀ U : Finset (Fin graph.components),
    graph.ConnectedWithin U → graph.ConnectedWithin (Finset.univ \ U) →
    vertexMass graph (fun j => Measure.real μ (geodesicComplementRegion Δ F z D (vertex j))) U ≤
      Measure.real μ univ / 2 →
    ∃ A : Set X, ∃ R : FiniteGeodesicPartition Δ hf F hs hd z hz A,
      IsConnected A ∧ IsConnected (interior Aᶜ) ∧
      (R.family : Set (Classes.Primitive Γ)) =
        (fun e => (edge e).val) '' (graph.crossingEdges U : Set (Fin edges)) ∧
      smallerSideArea Γ C A =
        vertexMass graph (fun j => Measure.real μ (geodesicComplementRegion Δ F z D (vertex j))) U

/-- The actual topological and measure identification for Step 5. -/
def NativeGeodesicGraphTarget : Prop :=
  ∀ (D : Set X) (P : FiniteGeodesicPartition Δ hf F hs hd z hz D),
    Nonempty (NativeGeodesicPartitionGraph Δ hf F hs hd z hz P)

end WP.Spectral.RelativeGeodesic
