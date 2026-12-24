import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualReturningCornerPhysicalLift
import Papers.WP.Proof.Geometry.ActualOriginalClassFromDouble
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

/-! A simple two-arm corner with a nonseam free class in the actual double
tightens along its exact original signed closing deck inside the cut piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFillingGeometry
open WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.GeodesicNeighborhood CompleteFiniteType
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.SupportRelativeCandidate
open PrimitiveAxisBridge ConvexDomain Axial Axial.Classification FreeLoops SubgroupLoops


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




include hs hd hz

set_option maxHeartbeats 950000 in
-- The actual primitive deck is compared in the intrinsic, doubled and ambient quotients.
/-- The literal original corner deck is hyperbolic, and its true axis
lies in the active open chamber once its doubled class is not a seam. -/
theorem actual_returning_corner_tightens_inside_piece
    (F₀ : C(I, ℍ)) (d : Γ) (hEnd : F₀ 1 = (d : SL(2, ℝ)) • F₀ 0)
    (hDom : range F₀ ⊆ C)
    (hSimple : (projectedLoop Δ F₀ ⟨d,pieceGroup_le Δ F z d.property⟩ hEnd).Simple)
    (w : Classes.Primitive E) (hNon : w ∉ T) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    (FreeLoops.primitiveLoop E (Classes.representative E w)).UnorientedFreelyHomotopic
      (projectedLoop E F₀ (wallEvenSLInclusion Γ C z hZ d) hEnd) →
    ∃ hHyp : 2 < |Matrix.trace (d : SL(2, ℝ)).val|,
      range (hyperbolicAxis d hHyp) ⊆ cutComponent Δ F z := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  intro hClass
  let dE := wallEvenSLInclusion Γ C z hZ d
  let fE := projectedLoop E F₀ dE hEnd
  let fG := projectedLoop Γ F₀ d hEnd
  have hSimpleE : fE.Simple := by
    intro s hS t hT he
    apply hSimple hS hT
    exact actual_closed_piece_ambient_projection_eq_of_double_eq Δ F hs hd z hz
      (F₀ s) (F₀ t) (hDom (mem_range_self s)) (hDom (mem_range_self t)) he
  have hSimpleG : fG.Simple :=
    projectedLoop_simple Γ Δ (pieceGroup_le Δ F z) _ hSimple F₀ (fun _ => rfl) d hEnd
  have hPos := positiveHomotopyLength_of_unorientedFreelyHomotopic _ fE
    (primitiveLoop_positiveHomotopyLength E (Classes.representative E w)) hClass
  have hHyp : 2 < |Matrix.trace (d : SL(2, ℝ)).val| :=
    hyperbolic_of_positiveHomotopyLength E fE hPos F₀ rfl dE hEnd
  let hPrimitive := primitive_of_simple_hyperbolic_lift Γ fG hSimpleG F₀
    (fun _ => rfl) d hEnd hHyp
  let hPrimitiveE := primitive_of_simple_hyperbolic_lift E fE hSimpleE F₀
    (fun _ => rfl) dE hEnd hHyp
  let u := PrimitiveAxisBridge.primitiveAxis Γ d hHyp hPrimitive
  let uE := PrimitiveAxisBridge.primitiveAxis E dE hHyp hPrimitiveE
  have hConnected : (C).Nonempty := ⟨z,interior_subset hZ⟩
  let v := restrictAxis Γ C hI hC hK hConnected u
  let vE := promoteClosedCutAxis Γ C hI hC hK hG z hZ (forgetAxis Γ C v)
  have hDeck : vE.deck = uE.deck := by
    have hRead := (promoteClosedCutAxis_data Γ C hI hC hK hG z hZ (forgetAxis Γ C v)).2.2
    change vE.deck = deckEquiv E (wallEvenSLInclusion Γ C z hZ
      ((deckEquiv Γ).symm (deckEquiv Γ d))) at hRead
    rw [MulEquiv.symm_apply_apply] at hRead
    exact hRead
  have hLift := freelyHomotopic_primitiveLoop_of_lift E fE F₀ rfl dE hEnd hHyp hPrimitiveE
  have hBoth := unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ hClass hLift
  have hW : Classes.classOf E uE = w := by
    rw [← Classes.class_representative E w]
    exact ((primitiveLoop_unorientedFreelyHomotopic_iff E _ _).mp hBoth).symm
  have hSame : Classes.classOf E vE = Classes.classOf E uE :=
    (Classes.class_eq_iff E _ _).mpr ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using hDeck.symm)⟩
  have hNew : Classes.classOf E vE ∉ T := (hSame.trans hW).symm ▸ hNon
  exact ⟨hHyp,actual_doubled_nonseam_chamber_axis_active Δ F hs hd z hz v hNew⟩

end WP.Geometry.HyperbolicModel.FiniteCut
