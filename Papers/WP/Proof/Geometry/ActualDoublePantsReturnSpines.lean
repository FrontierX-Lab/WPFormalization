import Papers.WP.Proof.Geometry.ActualPantsCompactCarriers
import Papers.WP.Proof.Geometry.ActualDoubleClosedCarrier
import Papers.WP.Proof.Geometry.ActualContactSpineNoncyclic
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffGeodesicCrossings

/-! A compact collared spine in the original half of a native double
retains its original half monodromy throughout its open collar. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open FiniteCut PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafNeighborhood

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
  (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
  (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
  (o : ℍ) (ho : o ∈ interior C)

local notation "E" => wallEvenSL Γ C o ho
local notation "πD" => OrbitSurface.projection E
local notation "ι" => wallLeftMap Γ C o ho

include hInv hClosed hConv hGeo in
/-- The open interior of a collar around a genuine graph in the closed
left half has lift stabilizer contained in that original half group. -/
theorem actual_double_open_collar_carried_by_closed_half :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    ∀ (_hFinite : OrbitSurface.area E univ ≠ ⊤)
      (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
      IsPreconnected N.support → N.support ⊆ range ι →
      ∀ (x : ℍ), x ∈ C → πD x ∈ N.support → componentGroup E (interior D.region) x ≤ Γ := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  intro hFinite N D hConn hLeft x hxC hxK
  let B := completeBorderedGeometry E hFinite
  let l := completeBorderedGeometry_originalMatrixLift E hFinite
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  have hxO := D.support_interior hxK
  have hxD : B.surface.project x ∈ D.region := interior_subset hxO
  have hS := carrierDeckGroup_eq_spine_of_fixed_homeomorph B.surface rfl l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) x hxK hxD
  have hDeck : carrierDeckGroup B.surface rfl l N.support x hxK =
      subregionDeckGroup E N.support x hxK := by
    ext δ
    rw [mem_carrierDeckGroup_iff_joinedIn,mem_subregionDeckGroup_iff_joinedIn]
    rfl
  have hUpper := actual_double_closed_chamber_monodromy_le Γ C hInv hClosed hConv hGeo o ho
    N.support hLeft x hxC hxK
  rw [actual_open_componentGroup_eq_path_monodromy E (interior D.region) isOpen_interior x hxO]
  refine le_trans ?_ hUpper
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g,?_ ,rfl⟩
  rw [← hDeck,← hS]
  apply (mem_carrierDeckGroup_iff_joinedIn B.surface rfl l D.region x hxD g).mpr
  exact ((mem_subregionDeckGroup_iff_joinedIn E (interior D.region) x hxO g).mp hg).mono
    (preimage_mono interior_subset)

/-- An original interval returning to the same seam in a native double,
with its two different lifted lines and its embedded projected arc. -/
structure DoubledSeamReturn (Δ : Subgroup SL(2, ℝ)) (F : Finset (Classes.Primitive Δ))
    (C : Set ℍ) where
  cuff : Classes.Primitive Δ
  cuff_mem : cuff ∈ F
  segment : ℝ → ℍ
  isometry : Isometry segment
  length : ℝ
  length_pos : 0 < length
  simple : InjOn (OrbitSurface.projection Δ ∘ segment) (Icc 0 length)
  firstLift : Δ
  lastLift : Δ
  first : segment 0 ∈ axisLift Δ cuff firstLift
  last : segment length ∈ axisLift Δ cuff lastLift
  different : axisLift Δ cuff firstLift ≠ axisLift Δ cuff lastLift
  interior_segment : ∀ t ∈ Ioo 0 length, segment t ∈ interior C

private theorem canonical_pants_area_congr
    (J K : Subgroup SL(2, ℝ)) [DiscreteTopology J] [IsCancelSMul J ℍ]
    [DiscreteTopology K] [IsCancelSMul K ℍ] (P Q : Set ℍ)
    (h : J = K) (hPQ : P = Q) : canonicalArea J P univ = canonicalArea K Q univ := by
  subst K Q
  rfl

/-- The original compact support of this return interval and its shore. -/
def DoubledSeamReturn.support {Δ : Subgroup SL(2, ℝ)} {F : Finset (Classes.Primitive Δ)}
    {C : Set ℍ} (a : DoubledSeamReturn Δ F C) : Set (OrbitSurface Δ) :=
  Classes.trace Δ a.cuff ∪ (OrbitSurface.projection Δ ∘ a.segment) '' Icc 0 a.length

variable (hB : IsCompact (boundary Γ C))
local notation "F" => seamClasses Γ C hInv hClosed hConv hGeo o ho hB

set_option maxHeartbeats 1650000 in
-- The seam cover, contact spine and smoothed collars retain their original matrix placements.
/-- Two true returning geodesic intervals in a single doubled original
pair of pants cannot have disjoint supports. This also applies to
opposite shores of a loop cuff before the original sewing. -/
theorem actual_doubled_pants_return_spines_must_meet :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ →
    canonicalArea Γ C univ = ENNReal.ofReal (2*Real.pi) →
    ∀ (a b : DoubledSeamReturn E F C), ¬ Disjoint a.support b.support := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  intro hFin hArea a b hab
  let hf := WP.V5.Stage1.CoreCatalogue.even_finite_area Γ C hInv hClosed hConv hGeo o ho hFin
  let B := completeBorderedGeometry E hf
  let l := completeBorderedGeometry_originalMatrixLift E hf
  let G := sourceDeck B.surface
  let : DiscreteTopology G := CollarLifted.actual_sourceDeck_discrete B.surface
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    exact sourceDeck_free B.surface
  have hO := interior_subset_cutOpen Γ C hInv hClosed hConv hGeo o ho hB ho
  have hDom := pieceDomain_eq Γ C hInv hClosed hConv hGeo o ho hB
  have hGroup := pieceGroup_eq Γ C hInv hClosed hConv hGeo o ho hB
  have hS := seamClasses_simple Γ C hInv hClosed hConv hGeo o ho hB
  have hD := seamClasses_disjoint Γ C hInv hClosed hConv hGeo o ho hB
  let P := FiniteCut.OriginalBD.borderedGeometry E F o hO hf hS hD
  have hEuler : P.negativeEuler = 1 := by
    have hGauss := P.gauss_bonnet
    change canonicalArea (pieceGroup E F o) (pieceDomain E F o) univ = _ at hGauss
    have hCongr := canonical_pants_area_congr (pieceGroup E F o) Γ (pieceDomain E F o) C
      hGroup hDom
    rw [hCongr,hArea] at hGauss
    have hReal := congrArg ENNReal.toReal hGauss
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hReal
    have he := mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
      ((mul_one (2*Real.pi)).trans hReal)
    exact_mod_cast he.symm
  have hStart (u : DoubledSeamReturn E F C) : πD (u.segment 0) ∈ Classes.trace E u.cuff :=
    (projection_axisLift E u.cuff u.firstLift).subset (mem_image_of_mem _ u.first)
  have hLast (u : DoubledSeamReturn E F C) : πD (u.segment u.length) ∈ Classes.trace E u.cuff :=
    (projection_axisLift E u.cuff u.lastLift).subset (mem_image_of_mem _ u.last)
  have hCompact (u : DoubledSeamReturn E F C) : IsCompact u.support := by
    apply IsCompact.union _ (isCompact_Icc.image ((OrbitSurface.continuous_projection E).comp
      u.isometry.continuous))
    change IsCompact (πD '' range (Classes.representative E u.cuff).axis)
    rw [← WP.V5.BoundaryRelabelProposal.primitive_loop_trace_image E
      (Classes.representative E u.cuff)]
    exact isCompact_range
      (FreeLoops.primitiveLoop E (Classes.representative E u.cuff)).map.continuous
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ :=
    normal_separation (hCompact a).isClosed (hCompact b).isClosed hab
  have make (u : DoubledSeamReturn E F C) (W : Set (OrbitSurface E)) (hW : IsOpen W)
      (hCover : u.support ⊆ W) :
      ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface E)) (D : NeighborhoodData N)
        (hx : πD (u.segment (u.length/2)) ∈ N.support),
        D.region ⊆ W ∧ IsConnected N.support ∧ N.support ⊆ range ι ∧
        u.segment (u.length/2) ∈ C ∧
        ¬ IsCyclic ((subregionDeckGroup E N.support (u.segment (u.length/2)) hx).map
          (wallEvenSL Γ C o ho).subtype) := by
    have hAway (t : ℝ) (ht : t ∈ Ioo 0 u.length) : πD (u.segment t) ∉ Classes.trace E u.cuff := by
      intro hOn
      exact (interior_subset_cutOpen Γ C hInv hClosed hConv hGeo o ho hB (u.interior_segment t ht))
        ⟨u.cuff,u.cuff_mem,hOn⟩
    obtain ⟨N,D,hN,hDW,_,_,_,_,_⟩ := moving_edge_returning_arc_collared_neighborhood_with_cells E
      u.cuff (hS u.cuff u.cuff_mem) u.segment u.isometry u.length u.length_pos u.simple
      (hStart u) (hLast u) hAway W hW hCover
    have hMid : u.length/2 ∈ Ioo 0 u.length := ⟨half_pos u.length_pos,half_lt_self u.length_pos⟩
    have hx : πD (u.segment (u.length/2)) ∈ N.support :=
      hN.symm ▸ Or.inr ⟨_,⟨hMid.1.le,hMid.2.le⟩,rfl⟩
    have hc : IsConnected (Classes.trace E u.cuff) :=
      (isConnected_range (Classes.representative E u.cuff).isometry.continuous).image _
        (OrbitSurface.continuous_projection E).continuousOn
    have ha : IsConnected ((πD ∘ u.segment) '' Icc 0 u.length) :=
      (isConnected_Icc u.length_pos.le).image _
        ((OrbitSurface.continuous_projection E).comp u.isometry.continuous).continuousOn
    have hConn : IsConnected N.support := hN.symm ▸
      hc.union ⟨πD (u.segment 0),hStart u,⟨0,⟨le_rfl,u.length_pos.le⟩,rfl⟩⟩ ha
    have hArcCarrier : u.segment '' Icc 0 u.length ⊆ C := by
      rw [← closure_Ioo u.length_pos.ne]
      exact (image_closure_subset_closure_image u.isometry.continuous).trans
        (closure_minimal (by rintro _ ⟨t,ht,rfl⟩; exact interior_subset (u.interior_segment t ht))
          hClosed)
    have hLeft : N.support ⊆ range ι := by
      rw [hN]
      rintro q (hq | ⟨t,ht,rfl⟩)
      · have hp : q ∈ FiniteCut.cutTrace E F := ⟨u.cuff,u.cuff_mem,hq⟩
        rw [seam_cutTrace_eq Γ C hInv hClosed hConv hGeo o ho hB] at hp
        exact image_subset_range _ _ hp
      · let q : C := ⟨u.segment t, hArcCarrier (mem_image_of_mem _ ht)⟩
        exact ⟨restrictedProjection Γ C q,wallLeftMap_restricted Γ C o ho q⟩
    have hSub : Classes.trace E u.cuff ∪ Classes.trace E u.cuff ∪
        (πD ∘ u.segment) '' Icc 0 u.length ⊆ N.support := by
      rw [union_self,← hN]
    have hNC := contact_arc_carrier_not_isCyclic E N.support u.cuff u.cuff
      u.firstLift u.lastLift u.different u.segment u.isometry.continuous u.length u.length_pos
      u.first u.last hSub (u.length/2) ⟨hMid.1.le,hMid.2.le⟩
    refine ⟨N,D,hx,hDW,hConn,hLeft,interior_subset (u.interior_segment _ hMid),?_⟩
    intro h
    let K := subregionDeckGroup E N.support (u.segment (u.length/2)) hx
    let S := K.map (wallEvenSL Γ C o ho).subtype
    let : IsCyclic S := h
    let e := Subgroup.equivMapOfInjective K (wallEvenSL Γ C o ho).subtype
      (wallEvenSL Γ C o ho).subtype_injective
    exact hNC (isCyclic_of_injective e.toMonoidHom e.injective)
  obtain ⟨N,D,hx,hDU,hCN,hLN,hxC,hNx⟩ := make a U hU hAU
  obtain ⟨M,Q,hy,hQV,hCM,hLM,hyC,hMy⟩ := make b V hV hBV
  let x := a.segment (a.length/2)
  let y := b.segment (b.length/2)
  have h₀ := actual_double_open_collar_carried_by_closed_half Γ C hInv hClosed hConv hGeo o ho
    hf N D hCN.isPreconnected hLN x hxC hx
  have h₁ := actual_double_open_collar_carried_by_closed_half Γ C hInv hClosed hConv hGeo o ho
    hf M Q hCM.isPreconnected hLM y hyC hy
  exact (actual_one_pants_cannot_carry_disjoint_compact_spines G l hf F hS hD o hO hEuler
    x y hx hy N.support_compact M.support_compact hCN hCM isOpen_interior isOpen_interior
    D.support_interior Q.support_interior hNx hMy (hGroup.symm ▸ h₀) (hGroup.symm ▸ h₁))
    (hUV.mono (interior_subset.trans hDU) (interior_subset.trans hQV))

end WP.Geometry.HyperbolicModel.ConvexDomain
