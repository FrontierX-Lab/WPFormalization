import Papers.WP.Proof.Geometry.ActualSelectedPieceTorusEssential
import Papers.WP.Proof.Geometry.ActualReturningContactGenerators
import Papers.WP.Proof.Geometry.ActualOppositeShoreReturnArcs
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces

/-! In a one-holed torus the same recorded returning ribbon has a new
essential frontier, with the signed original boundary period among its generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SupportRelativeCandidate
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.CoreDoubleSeam
open PrimitiveAxisBridge ConvexDomain Axial CompleteFiniteType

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

include hs hd hz in
private theorem signed_original_boundary_period_from_range
    (c : Classes.Primitive Δ) (hc : c ∈ F) (g : Δ)
    (hWall : axisLift Δ c g ⊆ frontier C)
    (u : ℝ → ℍ) (hu : Isometry u) (hU : range u = axisLift Δ c g) :
    ∃ δ : Γ, ∀ t, (δ : SL(2, ℝ)) • u t = u (t + Classes.length Δ c) := by
  let v := cutLiftAxis Δ c g
  let L := Classes.length Δ c
  let δ : Γ := ⟨cutLiftGenerator Δ c g,
    cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hc g hWall⟩
  have hv : Isometry v := cutLiftAxis_isometry Δ c g
  have hSub : range u ⊆ range v := by rw [hU,show range v = _ from cutLiftAxis_range Δ c g]
  have hStep (t : ℝ) : (δ : SL(2, ℝ)) • v t = v (t+L) := cutLiftGenerator_translates Δ c g t
  obtain ⟨r,hr | hr⟩ := actual_coincident_axis_parameters v u hv hu hSub
  · refine ⟨δ,fun t => ?_⟩
    rw [hr,hr,hStep,add_assoc]
  · refine ⟨δ⁻¹,fun t => ?_⟩
    have hEq := hStep (r-(t+L))
    rw [show r-(t+L)+L = r-t by ring] at hEq
    rw [hr,hr,← hEq,Subgroup.coe_inv,inv_smul_smul]

/-- The actual collar of a signed return has a new essential primitive
frontier in the one-holed torus, on precisely the given recorded graph. -/
theorem actual_selected_torus_returning_ribbon_essential_frontier
    (hFinite : OrbitSurface.area Δ univ ≠ ⊤)
    (hArea : (OrbitSurface.area Γ (imageDomain Γ C)).toReal = 2 * Real.pi)
    (hGenus : (OriginalBD.borderedGeometry Δ F z hz hFinite hs hd).genus = 1)
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    let L := Classes.length Δ c
    ∀ (d : DoubledSeamReturn E T C) (u : ℝ → ℍ) (b : ℝ)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (_M : RecordedThreeEdges N ![0, b, 0] ![b, L, a.length]
        ![π ∘ u, π ∘ u, π ∘ a.segment]),
      d.segment = a.segment → d.length = a.length →
      axisLift Δ c a.firstLift = axisLift E d.cuff d.firstLift →
      axisLift Δ c a.lastLift = axisLift E d.cuff d.lastLift →
      Isometry u → range u = axisLift Δ c a.firstLift →
      u 0 = a.segment 0 → π (u b) = π (a.segment a.length) →
      N.support = d.support → NeighborhoodSpineCollars D →
      N.vertices.card = 2 → Nat.card N.Edge = 3 →
      let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hI hC hK hG z hZ
        (pieceDomain_finite_area Δ hFinite F z hz)
      let B := completeBorderedGeometry E hED
      let l := completeBorderedGeometry_originalMatrixLift E hED
      ∃ (x : ℍ) (hx : B.surface.project x ∈ D.region) (w : B.curves.Primitive),
        PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
        carrierSubgroup B.surface rfl l D.region x hx ≤ Γ ∧
        w ∈ essentialGeodesics B N D CY rfl (sourceLoopStraightening B rfl l) ∧
        primitiveEquiv B.surface rfl B.curves l w ∉ T ∧ SimpleTrace B w := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  intro L d u b N D M hSeg hLen hF₀ hF₁ hu hU hStart hFinish hN hColl hV hEdge hED B l
  let A := axisLift Δ c a.firstLift
  let A' := axisLift Δ c a.lastLift
  have hA : A ∈ pieceBoundaryLiftLines Δ F z := ⟨⟨c,hc,a.firstLift,rfl⟩,a.first_frontier⟩
  have hA' : A' ∈ pieceBoundaryLiftLines Δ F z := ⟨⟨c,hc,a.lastLift,rfl⟩,a.last_frontier⟩
  have hDifferent : A ≠ A' := fun h => d.different (hF₀.symm.trans (h.trans hF₁))
  have hMid := component_subset_interior_domain Δ F z
    (a.open_segment _ ⟨half_pos a.length_pos,half_lt_self a.length_pos⟩)
  let P := liftFrame Δ c a.firstLift
  have hRange : range (conjugateAxis P) = A := (axisLift_eq_normalized Δ c a.firstLift).symm
  have hP : range (conjugateAxis P) ⊆ frontier C := hRange ▸ a.first_frontier
  obtain ⟨δ,hδ⟩ := signed_original_boundary_period_from_range Δ F hs hd z hz
    c hc a.firstLift a.first_frontier u hu hU
  have hδPreserves (s : ℝ) : (δ : SL(2, ℝ)) • conjugateAxis P s ∈ range (conjugateAxis P) := by
    have hU' : range u = A := hU
    have hsU : conjugateAxis P s ∈ range u := by
      rw [hU',← hRange]
      exact mem_range_self s
    obtain ⟨t,ht⟩ := hsU
    rw [hRange,← hU',← ht,hδ]
    exact mem_range_self _
  let δE : E := wallEvenSLInclusion Γ C z hZ δ
  have hStep : δE • u 0 = u L := by
    change (δ : SL(2, ℝ)) • u 0 = u L
    simpa only [zero_add] using hδ 0
  have hSimple : InjOn (π ∘ a.segment) (Icc 0 a.length) := by
    rw [← hSeg,← hLen]
    exact d.simple
  have hEnds : π (u 0) ≠ π (u b) := by
    rw [hStart,hFinish]
    intro he
    exact a.length_pos.ne (hSimple ⟨le_rfl,a.length_pos.le⟩ ⟨a.length_pos.le,le_rfl⟩ he)
  have hOuter : range (π ∘ u) = Classes.trace E d.cuff := by
    rw [range_comp,hU,hF₀,projection_axisLift]
  have hSupp : N.support = range (π ∘ u) ∪ (π ∘ a.segment) '' Icc 0 a.length := by
    rw [hN,hOuter]
    change Classes.trace E d.cuff ∪ (π ∘ d.segment) '' Icc 0 d.length = _
    rw [hSeg,hLen]
  have hSupp' : N.support = Classes.trace E d.cuff ∪ Classes.trace E d.cuff ∪
      (π ∘ a.segment) '' Icc 0 a.length := by
    rwa [union_self,← hOuter]
  exact actual_selected_torus_new_essential_frontier_from_interior_arc_spine Δ F hs hd z hz
    hFinite hArea hGenus P hP δ hδPreserves A A' hA hA' hDifferent a.segment a.isometry a.length
    a.length_pos a.first a.last hMid d.cuff d.cuff d.cuff_mem d.cuff_mem d.firstLift d.lastLift
    hF₀ hF₁ N D hSupp' hColl hV hEdge
    (actual_returning_contact_carrier_generators_with_waist E hED N D u a.segment hu.continuous
      a.isometry.continuous L b a.length a.length_pos δE hStep hStart hEnds M hSupp)

end WP.Geometry.HyperbolicModel.FiniteCut
