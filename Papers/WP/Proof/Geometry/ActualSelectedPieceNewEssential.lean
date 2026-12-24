import Papers.WP.Proof.Geometry.ActualSelectedPieceContactSpine
import Papers.WP.Proof.Geometry.ActualDoubleThreeEdgeEuler
import Papers.WP.Proof.Geometry.ActualContactSpineNoncyclic
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.DoubleArea
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeNeighborhoodLocalPaths

/-! In a selected original cut component of area greater than one
pair of pants, an actual contact spine has an essential new frontier class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.SourceLoops WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.LeafNeighborhood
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
local notation "ι" => wallLeftMap Π C z hZ
local notation "πD" => OrbitSurface.projection E
local notation "μ" => OrbitSurface.area Π (imageDomain Π C)

private theorem canonicalArea_univ_eq_of_group_domain_eq
    (G H : Subgroup SL(2, ℝ)) [DiscreteTopology G] [DiscreteTopology H]
    [IsCancelSMul G ℍ] [IsCancelSMul H ℍ]
    (X Y : Set ℍ) (hGroup : G = H) (hDomain : X = Y) :
    canonicalArea G X univ = canonicalArea H Y univ := by
  subst H
  subst Y
  rfl

section

include hs hd hz

set_option maxHeartbeats 1600000 in
-- The actual collar and marked graph determine the carrier and Euler calculation.
/-- A genuine embedded arc between original boundary lifts supplies an
essential frontier in a higher-area selected component when its midpoint
is in the actual interior. -/
theorem actual_selected_piece_new_essential_frontier_from_interior_arc_spine
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : 2 * Real.pi < (μ).toReal)
    (A A' : Set ℍ) (hA : A ∈ S) (hA' : A' ∈ S) (hAA' : A ≠ A')
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hEll : 0 < ell)
    (h₀ : a 0 ∈ A) (h₁ : a ell ∈ A')
    (hInterior : a (ell / 2) ∈ interior C) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    ∀ (c d : Classes.Primitive E) (_hc : c ∈ T) (_hdT : d ∈ T) (g k : E),
      A = axisLift E c g → A' = axisLift E d k →
      ∀ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
        N.support = Classes.trace E c ∪ Classes.trace E d ∪ (πD ∘ a) '' Icc 0 ell →
        NeighborhoodSpineCollars D → N.vertices.card = 2 → Nat.card N.Edge = 3 →
        let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
          (pieceDomain_finite_area Γ hFinite F z hz)
        let B := completeBorderedGeometry E hED
        let l := completeBorderedGeometry_originalMatrixLift E hED
        ∃ (x : ℍ) (hx : B.surface.project x ∈ D.region) (b : B.curves.Primitive),
          PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
          carrierSubgroup B.surface rfl l D.region x hx ≤ Π ∧
          b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
            (sourceLoopStraightening B rfl l) ∧
          primitiveEquiv B.surface rfl B.curves l b ∉ T ∧ SimpleTrace B b := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro c d hc hdT g k hAg hAk N D hN hColl hV hE hED B l
  have hStart : πD (a 0) ∈ Classes.trace E c := (projection_axisLift E c g).subset
    ⟨a 0,hAg ▸ h₀,rfl⟩
  have hEnd : πD (a ell) ∈ Classes.trace E d := (projection_axisLift E d k).subset
    ⟨a ell,hAk ▸ h₁,rfl⟩
  let J := (πD ∘ a) '' Icc 0 ell
  have hJ : IsPreconnected J := isPreconnected_Icc.image _
    ((OrbitSurface.continuous_projection E).comp ha.continuous).continuousOn
  have hTrace (e : Classes.Primitive E) : IsPreconnected (Classes.trace E e) := by
    change IsPreconnected (πD '' range (Classes.representative E e).axis)
    exact (isPreconnected_range (Classes.representative E e).isometry.continuous).image _
      (OrbitSurface.continuous_projection E).continuousOn
  have hStartJ : πD (a 0) ∈ J := ⟨0,⟨le_rfl,hEll.le⟩,rfl⟩
  have hEndJ : πD (a ell) ∈ J := ⟨ell,⟨hEll.le,le_rfl⟩,rfl⟩
  have hConn : IsPreconnected N.support := by
    rw [hN]
    have h := IsPreconnected.union (πD (a 0)) hStart hStartJ (hTrace c) hJ
    have h' := IsPreconnected.union (πD (a ell)) hEnd (Or.inr hEndJ) (hTrace d) h
    simpa only [union_left_comm,union_assoc,J] using h'
  have hClose (t : ℝ) (ht : t ∈ Icc 0 ell) : a t ∈ C := hK a ha 0 ell
    ((hC).frontier_subset (hA.2 h₀)) ((hC).frontier_subset (hA'.2 h₁)) t
    (by rwa [uIcc_of_le hEll.le])
  have hTraceRange (e : Classes.Primitive E) (he : e ∈ T) : Classes.trace E e ⊆ range ι := by
    intro p hp
    have hp' : p ∈ cutTrace E T := ⟨e,he,hp⟩
    rw [seam_cutTrace_eq Π C hI hC hK hG z hZ hB] at hp'
    exact image_subset_range _ _ hp'
  have hU : N.support ⊆ range ι := by
    rw [hN]
    rintro p ((hp | hp) | ⟨t,ht,rfl⟩)
    · exact hTraceRange c hc hp
    · exact hTraceRange d hdT hp
    · exact ⟨restrictedProjection Π C ⟨a t,hClose t ht⟩,wallLeftMap_restricted Π C z hZ _⟩
  let x := a (ell/2)
  have hXM : ell/2 ∈ Icc 0 ell := ⟨(half_pos hEll).le,(half_lt_self hEll).le⟩
  have hIntX : x ∈ interior C := hInterior
  have hXM' : πD x ∈ N.support := hN.symm ▸ (Or.inr ⟨ell/2,hXM,rfl⟩)
  have hNon := actual_complete_contact_spine_carrier_not_isCyclic E hED N D c d g k
    (hAg ▸ hAk ▸ hAA') a ha.continuous ell hEll (hAg ▸ h₀) (hAk ▸ h₁) hN.symm.subset _ hXM
  let K := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
    (sourceLoopStraightening B rfl l)
  have hNew : ∃ b ∈ K, primitiveEquiv B.surface rfl B.curves l b ∉ T := by
    by_contra! hOld
    have hSmall := actual_double_three_edge_euler_le_one_of_essential_seams Π C hI hC hK hG z hZ hB
      hED N D hConn hColl hV hE hU x hIntX hXM' hNon hOld
    let hOpenX := interior_subset_cutOpen Π C hI hC hK hG z hZ hB hIntX
    let hSimple := seamClasses_simple Π C hI hC hK hG z hZ hB
    let hDisj := seamClasses_disjoint Π C hI hC hK hG z hZ hB
    let Q := FiniteCut.OriginalBD.borderedGeometry E T x hOpenX hED hSimple hDisj
    have hComp : cutComponent E T x = cutComponent E T z := by
      symm
      apply cutComponent_eq_of_mem E T z x
      rw [cutComponent_eq_interior Π C hI hC hK hG z hZ hB]
      exact hIntX
    have hDomain : pieceDomain E T x = C := by
      change closure (cutComponent E T x) = C
      rw [hComp]
      exact pieceDomain_eq Π C hI hC hK hG z hZ hB
    have hPiece : pieceGroup E T x = Π := by
      have he : pieceGroup E T x = pieceGroup E T z :=
        congrArg (fun U : Set ℍ => (MulAction.stabilizer E U).map (Subgroup.subtype E)) hComp
      exact he.trans (pieceGroup_eq Π C hI hC hK hG z hZ hB)
    have hMeasure : Q.surface.area univ = μ := by
      change canonicalArea (pieceGroup E T x) (pieceDomain E T x) univ = μ
      exact (canonicalArea_univ_eq_of_group_domain_eq _ _ _ _ hPiece hDomain).trans
        (canonicalArea_univ Π C hI hC)
    have hMass := congrArg ENNReal.toReal (hMeasure.symm.trans Q.gauss_bonnet)
    rw [ENNReal.toReal_ofReal (by positivity)] at hMass
    have hReal : (Q.negativeEuler : ℝ) ≤ 1 := by exact_mod_cast hSmall
    nlinarith only [hMass,hReal,hArea,Real.pi_pos]
  obtain ⟨b,hb,hbt⟩ := hNew
  have hxD : B.surface.project x ∈ D.region := interior_subset (D.support_interior hXM')
  have hIncl := (actual_double_closed_chamber_three_edge_carrier Π C hI hC hK hG z hZ
    hED N D hConn hV hE hU x (interior_subset hIntX) hXM').1
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  let hPath : PathConnectedSpace D.region := WP.V5.Stage1.RNRegion.region_pathConnected N D ⟨_,hXM'⟩
  let : LocallyPathConnectedSpace ℍ :=
    Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface E) :=
    (OrbitSurface.isOpenQuotientMap_projection E).isQuotientMap.locallyPathConnectedSpace
  let hLocal : LocallyPathConnectedSpace D.region :=
    collared_neighborhood_locallyPathConnected N D hColl
  exact ⟨x,hxD,b,hPath,hLocal,hIncl,hb,hbt,essentialGeodesics_simple _ _ _ _ _ _ hb⟩

set_option maxHeartbeats 1600000 in
-- The same actual collared contact lets the carrier, Euler and coordinate proofs be shared.
/-- The actual bounded contact spine is eligible for the original
higher-area frontier argument with its exact graph preserved. -/
theorem actual_selected_piece_new_essential_frontier_from_contact_spine
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : 2 * Real.pi < (μ).toReal)
    (A A' : Set ℍ) (hA : A ∈ S) (hA' : A' ∈ S) (hAA' : A ≠ A')
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hEll : 0 < ell)
    (h₀ : a 0 ∈ A) (h₁ : a ell ∈ A')
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ell ≤ dist x y) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    ∀ (c d : Classes.Primitive E) (_hc : c ∈ T) (_hdT : d ∈ T) (g k : E),
      A = axisLift E c g → A' = axisLift E d k →
      ∀ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
        N.support = Classes.trace E c ∪ Classes.trace E d ∪ (πD ∘ a) '' Icc 0 ell →
        NeighborhoodSpineCollars D → N.vertices.card = 2 → Nat.card N.Edge = 3 →
        let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
          (pieceDomain_finite_area Γ hFinite F z hz)
        let B := completeBorderedGeometry E hED
        let l := completeBorderedGeometry_originalMatrixLift E hED
        ∃ (x : ℍ) (hx : B.surface.project x ∈ D.region) (b : B.curves.Primitive),
          PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
          carrierSubgroup B.surface rfl l D.region x hx ≤ Π ∧
          b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
            (sourceLoopStraightening B rfl l) ∧
          primitiveEquiv B.surface rfl B.curves l b ∉ T ∧ SimpleTrace B b :=
  actual_selected_piece_new_essential_frontier_from_interior_arc_spine
    Γ F hs hd z hz hFinite hArea A A' hA hA' hAA' a ha ell hEll h₀ h₁
    ((selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz
      A A' hA hA' hAA' a ha ell hEll h₀ h₁ hMin).1 _ ⟨half_pos hEll,half_lt_self hEll⟩)

set_option maxHeartbeats 1600000 in
-- The actual contact spine in the original double is used with the full carrier Euler theorem.
/-- A new doubled class has a genuine locally path-connected collar
whose original deck subgroup lies in the selected chamber. -/
theorem exists_actual_selected_piece_new_essential_contact_frontier_with_carrier
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hNC : ¬ IsCyclic Π) (hFront : (frontier C).Nonempty)
    (hArea : 2 * Real.pi < (μ).toReal) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
      (pieceDomain_finite_area Γ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let l := completeBorderedGeometry_originalMatrixLift E hED
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (x : ℍ) (hx : B.surface.project x ∈ D.region) (b : B.curves.Primitive),
      PathConnectedSpace D.region ∧ LocallyPathConnectedSpace D.region ∧
      carrierSubgroup B.surface rfl l D.region x hx ≤ Π ∧
      b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
        (sourceLoopStraightening B rfl l) ∧
      primitiveEquiv B.surface rfl B.curves l b ∉ T ∧ SimpleTrace B b := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro hED B l
  obtain ⟨A,hA,A',hA',hAA',a,ell,hEll,ha,h₀,h₁,hMin,_,_⟩ :=
    exists_selected_piece_contact_arc Γ F hs hd z hz hNC hFront
  obtain ⟨c,hc,d,hdT,g,k,hAg,hAk,N,D,hN,_,hColl,hV,hE,_⟩ :=
    selected_piece_contact_collared_spine_in_double Γ F hs hd z hz A A' hA hA' hAA'
      a ha ell hEll h₀ h₁ hMin
  obtain ⟨x,hx,b,hPath,hLocal,hIncl,hb,hNon,hSimple⟩ :=
    actual_selected_piece_new_essential_frontier_from_contact_spine
      Γ F hs hd z hz hFinite hArea A A' hA hA' hAA' a ha ell hEll h₀ h₁ hMin
      c d hc hdT g k hAg hAk N D hN hColl hV hE
  exact ⟨N,D,x,hx,b,hPath,hLocal,hIncl,hb,hNon,hSimple⟩

/-- A genuine new simple essential frontier geodesic occurs in the actual
double of any such cut piece with area strictly greater than a pair of pants. -/
theorem exists_actual_selected_piece_new_essential_contact_frontier
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hNC : ¬ IsCyclic Π) (hFront : (frontier C).Nonempty)
    (hArea : 2 * Real.pi < (μ).toReal) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
      (pieceDomain_finite_area Γ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let l := completeBorderedGeometry_originalMatrixLift E hED
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N)
      (b : B.curves.Primitive),
      b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
        (sourceLoopStraightening B rfl l) ∧
      primitiveEquiv B.surface rfl B.curves l b ∉ T ∧ SimpleTrace B b := by
  dsimp only
  obtain ⟨N,D,_,_,b,_,_,_,hb,hNon,hSimple⟩ :=
    exists_actual_selected_piece_new_essential_contact_frontier_with_carrier
      Γ F hs hd z hz hFinite hNC hFront hArea
  exact ⟨N,D,b,hb,hNon,hSimple⟩

end

end WP.Geometry.HyperbolicModel.FiniteCut
