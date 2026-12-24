import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Mathlib.Topology.Connected.Clopen

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology
open WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

/-- Only the true ambient frontier of the original core, with no geodesic seams. -/
def actualCoreCuspBoundaryPiece (c : ParabolicCuspClass Γ) :
    Set (frontier (deepParabolicTruncation Γ δ)) :=
  Subtype.val ⁻¹' frontier (cuspClassRegionAt Γ δ c)

include hf hδ hsmall in
theorem actualCoreFrontier_eq_cuspClass_frontiers :
    frontier (deepParabolicTruncation Γ δ) =
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c) := by
  rw [deepParabolicTruncation, frontier_compl]
  exact frontier_parabolicThinPart Γ hf δ hδ hsmall

include hf hδ hsmall in
theorem actualCoreCuspBoundaryPiece_cover :
    ⋃ c : ParabolicCuspClass Γ, actualCoreCuspBoundaryPiece Γ δ c = univ := by
  apply eq_univ_of_forall
  intro p
  have hp := (actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall).subset p.property
  obtain ⟨c, hc⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨c, hc⟩

include hδ hsmall in
theorem actualCoreCuspBoundaryPiece_pairwise :
    Pairwise (fun c d : ParabolicCuspClass Γ =>
      Disjoint (actualCoreCuspBoundaryPiece Γ δ c) (actualCoreCuspBoundaryPiece Γ δ d)) := by
  intro c d hcd
  exact disjoint_left.mpr fun _ hc hd =>
    disjoint_left.mp (cuspClassBoundaries_pairwiseDisjoint Γ δ hδ hsmall hcd) hc hd

theorem actualCoreCuspBoundaryPiece_isClosed (c : ParabolicCuspClass Γ) :
    IsClosed (actualCoreCuspBoundaryPiece Γ δ c) :=
  isClosed_frontier.preimage continuous_subtype_val

include hf hδ hsmall in
theorem actualCoreCuspBoundaryPiece_isClopen (c : ParabolicCuspClass Γ) :
    IsClopen (actualCoreCuspBoundaryPiece Γ δ c) := by
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hf
  have he : (actualCoreCuspBoundaryPiece Γ δ c)ᶜ =
      ⋃ d : {d : ParabolicCuspClass Γ // d ≠ c}, actualCoreCuspBoundaryPiece Γ δ d := by
    ext p
    constructor
    · intro hp
      have hall : p ∈ ⋃ d, actualCoreCuspBoundaryPiece Γ δ d := by
        rw [actualCoreCuspBoundaryPiece_cover Γ hf δ hδ hsmall]
        exact mem_univ p
      obtain ⟨d, hd⟩ := mem_iUnion.mp hall
      exact mem_iUnion.mpr ⟨⟨d, fun h => hp (h ▸ hd)⟩, hd⟩
    · intro hp hc
      obtain ⟨d, hd⟩ := mem_iUnion.mp hp
      exact disjoint_left.mp (actualCoreCuspBoundaryPiece_pairwise Γ δ hδ hsmall d.property) hd hc
  have hclosed : IsClosed (actualCoreCuspBoundaryPiece Γ δ c)ᶜ := by
    rw [he]
    exact isClosed_iUnion_of_finite fun d => actualCoreCuspBoundaryPiece_isClosed Γ δ d
  exact ⟨actualCoreCuspBoundaryPiece_isClosed Γ δ c, by simpa using hclosed.isOpen_compl⟩

/-- The circle is a real subspace of the same actual core frontier. -/
def actualCoreCuspBoundaryPieceHomeomorph (c : ParabolicCuspClass Γ) :
    actualCoreCuspBoundaryPiece Γ δ c ≃ₜ frontier (cuspClassRegionAt Γ δ c) :=
  (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : frontier (deepParabolicTruncation Γ δ) → OrbitSurface Γ)).homeomorphOfSubsetRange
      (by
      intro p hp
      refine ⟨⟨p, ?_⟩, rfl⟩
      rw [actualCoreFrontier_eq_cuspClass_frontiers Γ hf δ hδ hsmall]
      exact mem_iUnion.mpr ⟨c, hp⟩)

include hf hδ hsmall in
theorem actualCoreCuspBoundaryPiece_isConnected (c : ParabolicCuspClass Γ) :
    IsConnected (actualCoreCuspBoundaryPiece Γ δ c) := by
  obtain ⟨q, _hq, ⟨e⟩⟩ := exists_cuspClassBoundary_circle Γ δ hδ hsmall c
  let E := e.trans (actualCoreCuspBoundaryPieceHomeomorph Γ hf δ hδ hsmall c).symm
  exact isConnected_iff_connectedSpace.mpr
    (E.surjective.connectedSpace E.continuous)

/-- True boundary components are indexed by actual unoriented primitive cusp classes. -/
def actualCoreBoundaryComponentsEquiv :
    ConnectedComponents (frontier (deepParabolicTruncation Γ δ)) ≃ ParabolicCuspClass Γ :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (actualCoreCuspBoundaryPiece_isClopen Γ hf δ hδ hsmall)
    (actualCoreCuspBoundaryPiece_pairwise Γ δ hδ hsmall)
    (actualCoreCuspBoundaryPiece_cover Γ hf δ hδ hsmall)
    (actualCoreCuspBoundaryPiece_isConnected Γ hf δ hδ hsmall)

theorem actualCoreBoundaryComponentsEquiv_mk (c : ParabolicCuspClass Γ)
    (p : frontier (deepParabolicTruncation Γ δ))
    (hp : p.val ∈ frontier (cuspClassRegionAt Γ δ c)) :
    actualCoreBoundaryComponentsEquiv Γ hf δ hδ hsmall (ConnectedComponents.mk p) = c :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk _ _ _ _ p hp

include hf hδ hsmall in
theorem actualCoreBoundaryComponents_card :
    Nat.card (ConnectedComponents (frontier (deepParabolicTruncation Γ δ))) =
      Nat.card (ParabolicCuspClass Γ) :=
  Nat.card_congr (actualCoreBoundaryComponentsEquiv Γ hf δ hδ hsmall)

end WP.Geometry.HyperbolicCusps
