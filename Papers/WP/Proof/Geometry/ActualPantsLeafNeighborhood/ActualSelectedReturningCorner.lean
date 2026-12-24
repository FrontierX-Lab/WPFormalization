import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSignedReturnDoubledSpine
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PeriodicCuffPrimitiveClass
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningEssentialCornerChoice
import Papers.WP.Proof.Geometry.ActualSelectedPieceNewEssential
import Papers.WP.Proof.Geometry.ActualSelectedPieceFermiSeamReadout
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualSelectedTorusReturningFrontier

/-! A physical same-shore return in a higher-area piece has an essential
new frontier whose walk is one of the two actual cuff corners. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFillingGeometry
open WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.GeodesicNeighborhood CompleteFiniteType
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.SupportRelativeCandidate
open PrimitiveAxisBridge ConvexDomain Axial

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "hB" => selected_piece_boundary_isCompact Δ F hs hd z hz
local notation "T" => seamClasses Γ C hI hC hK hG z hZ hB
local notation "π" => OrbitSurface.projection E
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics


private theorem actual_complete_primitiveEquiv_eq
    (Q : Subgroup SL(2, ℝ)) [DiscreteTopology Q] [IsCancelSMul Q ℍ]
    (hQ : OrbitSurface.area Q univ ≠ ⊤) (c : Classes.Primitive Q) :
    let B := completeBorderedGeometry Q hQ
    let l := completeBorderedGeometry_originalMatrixLift Q hQ
    primitiveEquiv B.surface rfl B.curves l c = c := by
  dsimp only
  let B := completeBorderedGeometry Q hQ
  let l := completeBorderedGeometry_originalMatrixLift Q hQ
  let J := sourceIsometry B.surface rfl l
  have hJ (y : OrbitSurface Q) : J y = y := by
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Q y
    exact sourceIsometry_projection B.surface rfl l x
  have hTrace := primitiveEquiv_trace B.surface rfl B.curves l c
  change J '' Classes.trace Q (primitiveEquiv B.surface rfl B.curves l c) =
    Classes.trace Q c at hTrace
  rw [show (J : OrbitSurface Q → OrbitSurface Q) = id from funext hJ,image_id] at hTrace
  exact primitive_trace_injective Q hTrace

open _root_.Classical in
set_option maxHeartbeats 1700000 in
-- Limit the chamber, essential class and actual ribbon comparisons to this declaration.
/-- The original same-shore return in a high-area piece or one-holed torus supplies a new essential
named corner, with its exact cutoff and true chamber carrier. -/
theorem actual_selected_same_shore_essential_corner
    (hFinite : OrbitSurface.area Δ univ ≠ ⊤)
    (hArea : 2 * Real.pi < (OrbitSurface.area Γ (imageDomain Γ C)).toReal ∨
      ((OrbitSurface.area Γ (imageDomain Γ C)).toReal = 2 * Real.pi ∧
        (OriginalBD.borderedGeometry Δ F z hz hFinite hs hd).genus = 1))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hI hC hK hG z hZ
      (pieceDomain_finite_area Δ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let l := completeBorderedGeometry_originalMatrixLift E hED
    let H := sourceLoopStraightening B rfl l
    let L := Classes.length Δ c
    ∃ (u : ℝ → ℍ) (b : ℝ)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (M : RecordedThreeEdges N ![0, b, 0] ![b, L, a.length]
        ![π ∘ u, π ∘ u, π ∘ a.segment])
      (i : Fin 3) (e : Fin 3 ≃ D.rotation.BoundaryCycle N)
      (x : ℍ) (hx : B.surface.project x ∈ D.region) (w : B.curves.Primitive)
      (hp : (frontierCycle B N D CY (e i)).PositiveHomotopyLength),
      i ≠ 0 ∧
      D.rotation.cycleDarts N (e i) =
        {(M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,false)),
         (M.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,true))} ∧
      Isometry u ∧ range u = axisLift Δ c a.firstLift ∧ Periodic (π ∘ u) L ∧
      InjOn (OrbitSurface.projection Δ ∘ u) (Ico 0 L) ∧
      0 < b ∧ b < L ∧ u 0 = a.segment 0 ∧ π (u b) = π (a.segment a.length) ∧
      PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
      carrierSubgroup B.surface rfl l D.region x hx ≤ Γ ∧
      w ∈ essentialGeodesics B N D CY rfl H ∧
      straightenedLoop B rfl H (essentialFrontier B N D CY)
        (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY)
        (⟨e i,hp⟩ : EssentialCycle B N D CY) = w ∧
      w ∉ T ∧ SimpleTrace B w := by
  dsimp only
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hI hC hK hG z hZ
    (pieceDomain_finite_area Δ hFinite F z hz)
  let B := completeBorderedGeometry E hED
  let l := completeBorderedGeometry_originalMatrixLift E hED
  let H := sourceLoopStraightening B rfl l
  let L := Classes.length Δ c
  obtain ⟨d,u,b,N,D,M,hSeg,hLen,hG₀,hG₁,hu,hURange,hPer,hAmbient,hb,hbL,hStart,
      hFinish,hN,hColl,hV,hEdge,e,hCycles⟩ :=
    actual_signed_return_has_oriented_doubled_spine Δ F hs hd z hz c hc a
  let A := axisLift Δ c a.firstLift
  let A' := axisLift Δ c a.lastLift
  have hA : A ∈ pieceBoundaryLiftLines Δ F z :=
    ⟨⟨c,hc,a.firstLift,rfl⟩,a.first_frontier⟩
  have hA' : A' ∈ pieceBoundaryLiftLines Δ F z :=
    ⟨⟨c,hc,a.lastLift,rfl⟩,a.last_frontier⟩
  have hDifferent : A ≠ A' := fun h =>
    d.different (hG₀.symm.trans (h.trans hG₁))
  have hMid : a.segment (a.length/2) ∈ interior C :=
    component_subset_interior_domain Δ F z
      (a.open_segment _ ⟨half_pos a.length_pos,half_lt_self a.length_pos⟩)
  have hSupport : N.support = Classes.trace E d.cuff ∪ Classes.trace E d.cuff ∪
      (π ∘ a.segment) '' Icc 0 a.length := by
    rw [union_self,hN]
    change Classes.trace E d.cuff ∪ (π ∘ d.segment) '' Icc 0 d.length = _
    rw [hSeg,hLen]
  have hFound : ∃ (x : ℍ) (hx : B.surface.project x ∈ D.region) (w : B.curves.Primitive),
      PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
      carrierSubgroup B.surface rfl l D.region x hx ≤ Γ ∧
      w ∈ essentialGeodesics B N D CY rfl H ∧
      primitiveEquiv B.surface rfl B.curves l w ∉ T ∧ SimpleTrace B w := by
    rcases hArea with hLarge | ⟨hTorus,hGenus⟩
    · exact actual_selected_piece_new_essential_frontier_from_interior_arc_spine
        Δ F hs hd z hz hFinite hLarge A A' hA hA' hDifferent a.segment a.isometry
        a.length a.length_pos a.first a.last hMid d.cuff d.cuff d.cuff_mem d.cuff_mem
        d.firstLift d.lastLift hG₀ hG₁ N D hSupport hColl hV hEdge
    · exact actual_selected_torus_returning_ribbon_essential_frontier
        Δ F hs hd z hz hFinite hTorus hGenus c hc a d u b N D M
        hSeg hLen hG₀ hG₁ hu hURange hStart hFinish hN hColl hV hEdge
  obtain ⟨x,hx,w,hPath,hLocal,hIncl,hW,hNew,hSimple⟩ := hFound
  obtain ⟨hAx,k,_,_,hPrint,hOriginal,hDouble,hTr,_⟩ :=
    selected_piece_fermi_seam_readout Δ F hs hd z hz c hc a.firstLift a.first_frontier
  have hEq : k = d.cuff := primitive_trace_injective E
    (hTr.trans ((congrArg (fun q : Set ℍ => π '' q) (hPrint.trans hG₀)).trans
      (projection_axisLift E d.cuff d.firstLift)))
  have hTrueLen : L = Classes.length E d.cuff := hOriginal.symm.trans
    (hDouble.symm.trans (congrArg (Classes.length E) hEq))
  have hOldCycle : D.rotation.cycleDarts N (e 0) = {(M.index 0,false),(M.index 1,false)} :=
    hCycles 0
  have hWalk := actual_returning_old_boundary_freelyHomotopic_cuff E
    u a.segment hu L b a.length hPer N D M (e 0) hOldCycle
  have hPrimitive := actual_periodic_cuff_loop_primitive_class E d.cuff d.firstLift u hu
    (hURange.trans hG₀) L hTrueLen hPer
  have hOld : (primitiveLoop B d.cuff).UnorientedFreelyHomotopic
      (frontierCycle B N D CY (e 0)) :=
    ClosedLoop.unoriented_trans hPrimitive (ClosedLoop.unoriented_symm (Or.inl hWalk))
  have hwDifferent : w ≠ d.cuff := by
    intro he
    apply hNew
    rw [he,actual_complete_primitiveEquiv_eq E hED d.cuff]
    exact d.cuff_mem
  obtain ⟨i,hPos,hi,hChoice⟩ := actual_essential_returning_frontier_uses_corner
    B rfl H N D CY e d.cuff w hOld hwDifferent hW
  have hNewW : w ∉ T := by
    rwa [actual_complete_primitiveEquiv_eq E hED w] at hNew
  exact ⟨u,b,N,D,M,i,e,x,hx,w,hPos,hi,hCycles i,hu,hURange,hPer,hAmbient,hb,hbL,hStart,hFinish,
    hPath,hLocal,hIncl,
    hW,hChoice,hNewW,hSimple⟩

end WP.Geometry.HyperbolicModel.FiniteCut
