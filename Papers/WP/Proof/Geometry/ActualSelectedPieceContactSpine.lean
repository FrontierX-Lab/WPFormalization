import Papers.WP.Proof.Geometry.ActualSelectedPieceContactDouble
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingSpine
import Papers.WP.Proof.Local.AnnularHull.CutLines
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! The exact doubled seam preserves both original boundary lifts. The
shortest contact arc then gives a collared regular neighborhood on the
actual finite-type double, avoiding all other seam curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.LeafNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.SupportRelativeCandidate

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "S" => pieceBoundaryLiftLines Γ F z
local notation "hI" => pieceDomain_invariant Γ F z
local notation "hC" => pieceDomain_closed Γ F z
local notation "hK" => pieceDomain_geodesicallyConvex Γ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Γ F z (mem_cutComponent Γ F z hz)
local notation "hB" => selected_piece_boundary_isCompact Γ F hs hd z hz
local notation "E" => wallEvenSL Π C z hZ
local notation "T" => seamClasses Π C hI hC hK hG z hZ hB

section

include hs hd hz

private theorem selectedPieceDoubleDiscrete : DiscreteTopology E :=
  wallEvenSL_discrete Π C hI hC hK hG z hZ
private theorem selectedPieceDoubleFree : IsCancelSMul E ℍ :=
  wallEvenSL_free Π C hI hC hK hG z hZ

/-- Each selected physical boundary lift is exactly a lift of one simple
primitive seam in the original geometric double of the selected component. -/
theorem selected_piece_boundary_lift_is_actual_double_seam (L : Set ℍ) (hL : L ∈ S) :
    ∃ c ∈ T, ∃ g : E, L = axisLift E c g := by
  let : DiscreteTopology E := selectedPieceDoubleDiscrete Γ F hs hd z hz
  let : IsCancelSMul E ℍ := selectedPieceDoubleFree Γ F hs hd z hz
  obtain ⟨c,_,g,hEq⟩ := hL.1
  have hLine : L = range (conjugateAxis (liftFrame Γ c g)) :=
    hEq.trans (axisLift_eq_normalized Γ c g)
  have hSub : L ⊆ upstairsCut E T :=
    hL.2.trans (frontier_subset_upstairsCut Π C hI hC hK hG z hZ hB)
  have hConn : IsPreconnected L :=
    hLine ▸ isPreconnected_range (isometry_conjugateAxis _).continuous
  have hNon : L.Nonempty := hLine ▸ range_nonempty _
  obtain ⟨d,hdT,δ,hδ⟩ := WP.V5.Local.AnnularHull.preconnected_cut_subset_line E T
    (seamClasses_simple Π C hI hC hK hG z hZ hB)
    (seamClasses_disjoint Π C hI hC hK hG z hZ hB) L hSub hConn hNon
  rw [hLine,axisLift_eq_normalized] at hδ
  exact ⟨d,hdT,δ,hLine.trans ((geodesicLine_eq_of_subset _ _ hδ).trans
    (axisLift_eq_normalized E d δ).symm)⟩

set_option maxHeartbeats 800000 in
-- The two cases use the original returning or connecting ribbon-surgery construction.
/-- Thickening the actual shortest contact in its doubled source gives the
true three-edge embedded spine and a collared neighborhood avoiding every
other original seam, even for two ambient copies of the same old cuff. -/
theorem selected_piece_contact_collared_spine_in_double
    (A B : Set ℍ) (hA : A ∈ S) (hB' : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    letI : DiscreteTopology E := selectedPieceDoubleDiscrete Γ F hs hd z hz
    letI : IsCancelSMul E ℍ := selectedPieceDoubleFree Γ F hs hd z hz
    letI : DecidableEq (Classes.Primitive E) := Classical.decEq _
    ∃ c ∈ T, ∃ d ∈ T, ∃ g h : E,
      A = axisLift E c g ∧ B = axisLift E d h ∧
      ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface E)) (D : NeighborhoodData N),
        N.support = Classes.trace E c ∪ Classes.trace E d ∪
          (OrbitSurface.projection E ∘ a) '' Icc 0 ℓ ∧
        D.region ⊆ (cutTrace E (Finset.erase (Finset.erase T c) d))ᶜ ∧ NeighborhoodSpineCollars D ∧
        N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
          Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 := by
  classical
  let : DiscreteTopology E := selectedPieceDoubleDiscrete Γ F hs hd z hz
  let : IsCancelSMul E ℍ := selectedPieceDoubleFree Γ F hs hd z hz
  obtain ⟨c,hc,g,hAg⟩ := selected_piece_boundary_lift_is_actual_double_seam Γ F hs hd z hz A hA
  obtain ⟨d,hdT,h,hBh⟩ := selected_piece_boundary_lift_is_actual_double_seam Γ F hs hd z hz B hB'
  have hArc := selected_piece_contact_arc_embeds_in_actual_double Γ F hs hd z hz A B hA hB' hAB
    a ha ℓ hℓ h₀ h₁ hMin
  have hOpen := (selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz
    A B hA hB' hAB a ha ℓ hℓ h₀ h₁ hMin).1
  have hAvoid (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : OrbitSurface.projection E (a t) ∉ cutTrace E T :=
    interior_subset_cutOpen Π C hI hC hK hG z hZ hB (hOpen t ht)
  have hSimple := seamClasses_simple Π C hI hC hK hG z hZ hB
  have hDisj := seamClasses_disjoint Π C hI hC hK hG z hZ hB
  have hStart : OrbitSurface.projection E (a 0) ∈ Classes.trace E c :=
    (projection_axisLift E c g).subset ⟨a 0,hAg ▸ h₀,rfl⟩
  have hEnd : OrbitSurface.projection E (a ℓ) ∈ Classes.trace E d :=
    (projection_axisLift E d h).subset ⟨a ℓ,hBh ▸ h₁,rfl⟩
  let U := (cutTrace E (Finset.erase (Finset.erase T c) d))ᶜ
  have hU : IsOpen U := (cutTrace_compact E _).isClosed.isOpen_compl
  have hKeep (p : OrbitSurface E) (hp : p ∈ Classes.trace E c ∪ Classes.trace E d) : p ∈ U := by
    rintro ⟨e,he,hpe⟩
    obtain ⟨hNEd,he'⟩ := Finset.mem_erase.mp he
    obtain ⟨hNEc,heT⟩ := Finset.mem_erase.mp he'
    rcases hp with hp | hp
    · exact disjoint_left.mp (hDisj e heT c hc hNEc) hpe hp
    · exact disjoint_left.mp (hDisj e heT d hdT hNEd) hpe hp
  have hSub : Classes.trace E c ∪ Classes.trace E d ∪
      (OrbitSurface.projection E ∘ a) '' Icc 0 ℓ ⊆ U := by
    rintro p (hp | ⟨t,ht,rfl⟩)
    · exact hKeep p hp
    by_cases htI : t ∈ Ioo 0 ℓ
    · rintro ⟨e,he,hpe⟩
      exact hAvoid t htI ⟨e,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he),hpe⟩
    · have hEndCases : t = 0 ∨ t = ℓ := by
        by_contra h'
        push Not at h'
        exact htI ⟨lt_of_le_of_ne ht.1 h'.1.symm,lt_of_le_of_ne ht.2 h'.2⟩
      rcases hEndCases with rfl | rfl
      · exact hKeep _ (Or.inl hStart)
      · exact hKeep _ (Or.inr hEnd)
  refine ⟨c,hc,d,hdT,g,h,hAg,hBh,?_⟩
  by_cases he : c = d
  · subst d
    simp only [union_self] at hSub ⊢
    obtain ⟨N,D,hSup,hD,hCollar,hV,hE,hCycles,_⟩ :=
      moving_edge_returning_arc_collared_neighborhood_with_cells E c (hSimple c hc)
        a ha ℓ hℓ hArc hStart hEnd (fun t ht h => hAvoid t ht ⟨c,hc,h⟩) U hU hSub
    exact ⟨N,D,hSup,hD,hCollar,hV,(Nat.card_eq_fintype_card).trans hE,hCycles⟩
  · obtain ⟨N,D,hSup,hD,hCollar,hCycles,_,hV,hE⟩ :=
      moving_edge_connecting_arc_collared_neighborhood_with_cells E c d (hSimple c hc)
        (hSimple d hdT) (hDisj c hc d hdT he) a ha ℓ hℓ hArc hStart hEnd
        (fun t ht h => hAvoid t ht (h.elim (fun h => ⟨c,hc,h⟩) (fun h => ⟨d,hdT,h⟩))) U hU hSub
    exact ⟨N,D,hSup,hD,hCollar,hV,hE,hCycles⟩

end

end WP.Geometry.HyperbolicModel.FiniteCut
