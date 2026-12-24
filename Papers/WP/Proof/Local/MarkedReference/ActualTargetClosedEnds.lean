import Papers.WP.Proof.Local.MarkedReference.ActualMarkedTargetFunnels
import Papers.WP.Proof.Geometry.ActualClosedCuspCylinders
import Papers.WP.Proof.Geometry.ActualFiniteCutDepthPair

/-! The same actual target compact cut is surrounded by its exact closed
cusp and funnel cylinders, indexed by the genuine marked boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport WP.Topology
open PrimitiveAxisBridge Axial Classification FiniteCut PhysicalCuspLabels
open WP.V5.Stage1.MarkedQuotientTransport

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary D C
local notation "J" => ConnectedComponents B
local notation "A" => markedBoundaryPrimitiveAxis Δ F hs hd z hz
local notation "π" => OrbitSurface.projection D
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hConv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hGeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "d" => finiteCutDepthSupport Δ F z hz
local notation "W" => markedTargetFunnelWall Δ F hs hd z hz

/-- The same compact cut viewed in the original full target quotient. -/
def actualTargetCompactSet : Set (OrbitSurface D) :=
  imageDomain D C ∩ deepParabolicTruncation D e

/-- The literal inclusions identify the compact cut with its ambient carrier. -/
def actualTargetCompactHomeomorph :
    finiteCutCompactCore Δ F z hz ≃ₜ actualTargetCompactSet Δ F z hz := by
  let K := finiteCutCompactCore Δ F z hz
  have hK (p : Space D C) : p ∈ K ↔ p.val ∈ deepParabolicTruncation D e := by
    change p ∈ K ↔ p.val ∉ parabolicThinPart D e
    have h : p ∉ K ↔ p.val ∈ parabolicThinPart D e := by
      change p ∈ Kᶜ ↔ p ∈ Subtype.val ⁻¹' parabolicThinPart D e
      rw [finiteCutCompactCore_complement]
    simpa only [not_not] using not_congr h
  exact {
    toFun p := ⟨p.val.val,⟨p.val.property,(hK p.val).mp p.property⟩⟩
    invFun p := ⟨⟨p.val,p.property.1⟩,(hK _).mpr p.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

theorem actualTargetCompactSet_isClosed : IsClosed (actualTargetCompactSet Δ F z hz) :=
  (imageDomain_closed D C hI hC).inter
    (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart D e).isClosed_compl

/-- The angular space is the original signed cusp circle or original
primitive hyperbolic period circle, according to the true physical mark. -/
def actualTargetEndCircle : markedIndex Δ F z → Type :=
  Sum.elim (fun j => AddCircle (translationLength (((deckEquiv D).symm ((A j).deck) : D) : SL(2, ℝ))))
    (fun c => AddCircle (cuspClassShift D c))

instance (i : markedIndex Δ F z) : TopologicalSpace (actualTargetEndCircle Δ F hs hd z hz i) := by
  cases i <;> exact inferInstanceAs (TopologicalSpace (AddCircle _))

/-- The actual closed end carriers selected by the true marks. -/
def actualTargetClosedEndSets : markedIndex Δ F z → Set (OrbitSurface D) :=
  Sum.elim (markedTargetFunnel Δ F hs hd z hz) (fun c => closure (cuspClassRegionAt D e c))

private theorem target_cusp_end_inside (c : ParabolicCuspClass D) :
    closure (cuspClassRegionAt D e c) ⊆ interior (imageDomain D C) := by
  have hmono := classRegion_mono D e d (finiteCutDepthSupport_bounds Δ F z hz).2.1.le c
  exact (closure_mono hmono).trans ((finiteCut_depth_support_inside Δ F z hz c).trans
    (componentOrbitImage_eq_domain_interior Δ F z hz).subset)

private theorem target_funnel_end_outside (j : J) :
    Disjoint (markedTargetFunnel Δ F hs hd z hz j) (interior (imageDomain D C)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hy
  have hInt : x ∈ interior C := by
    change x ∈ π ⁻¹' interior (imageDomain D C) at hy
    rwa [preimage_interior D C hI] at hy
  have hxAway : x ∈ (interior C)ᶜ :=
    closure_minimal
      (fun _ hu hi => disjoint_left.mp (wallOutside_disjoint_domain C hConv z hZ (W j))
        hu (interior_subset hi)) isOpen_interior.isClosed_compl hx
  exact hxAway hInt

/-- The exact closed original ends form the cylindrical decomposition
along the actual compact cut, with radial zero precisely on that cut. -/
def actualTargetClosedCylinderEnds :
    ClosedCylinderEnds (actualTargetCompactSet Δ F z hz) (actualTargetEndCircle Δ F hs hd z hz) := by
  let U := wallOutside C z hZ
  let hChart (j : J) := actual_wallOutside_closed_cylinder C z hZ D hI hC hConv hGeo
    (W j) (A j) rfl
  choose hγ R hR using hChart
  let τ := actualClosedCuspCylinders D e (finiteCutCoreDepth_pos Δ F z hz)
    (finiteCutCoreDepth_lt_quarter Δ F z hz)
  refine {
    ends := actualTargetClosedEndSets Δ F hs hd z hz
    closed := ?_
    disjoint := ?_
    covers := ?_
    chart := ?_
    zero_iff := ?_ }
  · intro i
    cases i with
    | inl j => exact markedTargetFunnel_isClosed Δ F hs hd z hz j
    | inr c => exact isClosed_closure
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact markedTargetFunnel_pairwise_disjoint Δ F hs hd z hz
          (fun h => hij (congrArg Sum.inl h))
      | inr c =>
        exact (target_funnel_end_outside Δ F hs hd z hz i).mono_right
          (target_cusp_end_inside Δ F z hz c)
    | inr c =>
      cases j with
      | inl j =>
        exact ((target_funnel_end_outside Δ F hs hd z hz j).mono_right
          (target_cusp_end_inside Δ F z hz c)).symm
      | inr b => exact τ.disjoint (fun h => hij (congrArg Sum.inr h))
  · apply eq_univ_of_forall
    intro x
    by_cases hxC : x ∈ imageDomain D C
    · by_cases hx : x ∈ deepParabolicTruncation D e
      · exact Or.inl ⟨hxC,hx⟩
      · have hx' : x ∈ parabolicThinPart D e := not_not.mp hx
        rw [parabolicThinPart_eq_cuspClassRegions] at hx'
        obtain ⟨c,hc⟩ := mem_iUnion.mp hx'
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inr c,subset_closure hc⟩)
    · obtain ⟨j,hj⟩ := markedTargetFunnel_covers_outside Δ F hs hd z hz hxC
      exact Or.inr (mem_iUnion.mpr ⟨Sum.inl j,hj⟩)
  · intro i
    cases i with
    | inl j => exact R j
    | inr c => exact τ.chart c
  · intro i
    cases i with
    | inr c =>
      intro x
      have hX : x.val ∈ imageDomain D C := interior_subset (target_cusp_end_inside Δ F z hz c x.property)
      change (x.val ∈ imageDomain D C ∧ x.val ∈ deepParabolicTruncation D e) ↔ _
      rw [and_iff_right hX]
      exact τ.zero_iff c x
    | inl j =>
      rintro ⟨_,x,hx,rfl⟩
      change ((π x ∈ imageDomain D C) ∧ (π x ∈ deepParabolicTruncation D e)) ↔
        ((R j) (imageProjection π (closure (U (W j))) ⟨x,hx⟩)).1.val = 0
      rw [(hR j ⟨x,hx⟩).1]
      constructor
      · rintro ⟨hIx,_⟩
        have hxC : x ∈ C := by
          change x ∈ π ⁻¹' imageDomain D C at hIx
          rwa [preimage_imageDomain D C hI] at hIx
        have hb := (closure_wallOutside C z hZ (W j)).subset hx
        exact hb.resolve_left (fun h => disjoint_left.mp (wallOutside_disjoint_domain C hConv z hZ (W j)) h hxC)
      · intro hxB
        have hxF : x ∈ frontier C := (W j).property.choose_spec.2 hxB
        have hxInt : π x ∈ frontier (imageDomain D C) := by
          change x ∈ π ⁻¹' frontier (imageDomain D C)
          rwa [preimage_frontier D C hI]
        refine ⟨mem_image_of_mem _ ((hC).frontier_subset hxF),?_⟩
        change π x ∉ parabolicThinPart D e
        rw [parabolicThinPart_eq_cuspClassRegions]
        intro hthin
        obtain ⟨c,hc⟩ := mem_iUnion.mp hthin
        exact disjoint_left.mp disjoint_interior_frontier
          (target_cusp_end_inside Δ F z hz c (subset_closure hc)) hxInt

end WP.V5.Local.MarkedReference
