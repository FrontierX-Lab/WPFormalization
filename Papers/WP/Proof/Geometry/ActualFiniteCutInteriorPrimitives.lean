import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.Periods Axial.PrimitiveRoots
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.HyperbolicPacking

/-- A whole original isometric axis in a closed geodesically convex domain is either
entirely interior or entirely frontier, with no tangent/boundary dichotomy assumed. -/
lemma isometric_axis_interior_or_frontier (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (a : ℝ → ℍ) (ha : Isometry a) (hsub : range a ⊆ C) :
    range a ⊆ interior C ∨ range a ⊆ frontier C := by
  by_cases hex : ∃ s : ℝ, a s ∈ interior C
  · left
    obtain ⟨s, hs⟩ := hex
    rintro _ ⟨t, rfl⟩
    by_cases hst : s = t
    · simpa only [← hst] using hs
    let r := 2 * t - s
    have hbt : t ∈ uIcc s r := by
      rcases le_total s t with hle | hle
      · rw [uIcc_of_le (show s ≤ r by dsimp only [r]; linarith)]
        exact ⟨hle, by dsimp only [r]; linarith⟩
      · rw [uIcc_of_ge (show r ≤ s by dsimp only [r]; linarith)]
        exact ⟨by dsimp only [r]; linarith, hle⟩
    have hbtw : Wbtw ℝ s t r := mem_segment_iff_wbtw.mp
      (show t ∈ segment ℝ s r by simpa only [segment_eq_uIcc] using hbt)
    have hreal : dist s t + dist t r = dist s r := dist_add_dist_eq_iff.mpr hbtw
    have he : dist (a s) (a t) + dist (a t) (a r) = dist (a s) (a r) := by
      simpa only [ha.dist_eq] using hreal
    have hseg := metric_between_mem_klein_segment (a s) (a r) (a t) he
    have hleft : klein (a s) ≠ klein (a t) := fun h => hst (ha.injective (klein_injective h))
    have hright : klein (a r) ≠ klein (a t) := by
      intro h
      have hh := ha.injective (klein_injective h)
      exact hst (by dsimp only [r] at hh; linarith)
    have hopen := mem_openSegment_of_ne_left_right hleft hright hseg
    have hsK : klein (a s) ∈ interior (klein '' C) := by
      change a s ∈ klein ⁻¹' interior (klein '' C)
      rwa [preimage_interior_klein_image]
    have htK := (convex_klein_image C hconv).openSegment_interior_self_subset_interior hsK
      ⟨a r, hsub (mem_range_self r), rfl⟩ hopen
    change a t ∈ klein ⁻¹' interior (klein '' C) at htK
    rwa [preimage_interior_klein_image] at htK
  · right
    rintro x ⟨t, rfl⟩
    rw [hc.frontier_eq]
    exact ⟨hsub (mem_range_self t), fun ht => hex ⟨t, ht⟩⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Nonboundary means the actual projected trace is not wholly in the actual frontier. -/
def InteriorCutPrimitive (F : Finset (Classes.Primitive Δ)) (z : ℍ) :=
  {c : Classes.Primitive (pieceGroup Δ F z) //
    ¬ Classes.trace (pieceGroup Δ F z) c ⊆
      frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))}

/-- The geometric dichotomy supplies genuine U-containment for each nonboundary class. -/
theorem interiorCutPrimitive_axis_subset (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) (c : InteriorCutPrimitive Δ F z) :
    range (Classes.representative (pieceGroup Δ F z) c.val).axis ⊆ cutComponent Δ F z := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  let u := Classes.representative Γ c.val
  have hsub := primitiveAxis_range_subset Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    ((pieceDomain_interior_nonempty Δ F z hz).mono interior_subset) u
  rcases isometric_axis_interior_or_frontier C (pieceDomain_closed Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z) u.axis u.isometry hsub with hi | hb
  · rwa [pieceDomain_interior_eq_component Δ F z hz] at hi
  · apply False.elim
    apply c.property
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hb hx

/-- Boundary classes are finite through true physical components; no ambient class injection. -/
theorem finite_boundaryCutPrimitive_classes (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    Set.Finite {c : Classes.Primitive (pieceGroup Δ F z) |
      Classes.trace (pieceGroup Δ F z) c ⊆
        frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))} := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  have : Finite (ConnectedComponents (boundary Γ C)) :=
    finite_cut_boundary_components Δ F hs hd z hz
  have hfin : Finite (BoundaryPrimitiveClass Γ C) :=
    Finite.of_injective (boundaryClassComponent Γ C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z))
      (boundaryClassComponent_injective Γ C (pieceDomain_invariant Δ F z)
        (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz))
  exact @Set.toFinite (Classes.Primitive Γ) _ hfin

/-- Only an actual interior axis is promoted to Δ. Its true primitivity is proved
because every alleged ambient root preserves the same axis and hence lies in Γ_U. -/
def promoteInteriorCutAxis (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (u : PrimitiveAxis (DeckGroup (pieceGroup Δ F z)) univ)
    (hU : range u.axis ⊆ cutComponent Δ F z) : PrimitiveAxis (DeckGroup Δ) univ := by
  let Γ := pieceGroup Δ F z
  let g : Γ := (deckEquiv Γ).symm u.deck
  let gΔ : Δ := ⟨g, pieceGroup_le Δ F z g.property⟩
  have hd : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have htrans (t : ℝ) : (gΔ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have hh := u.translates t
    rw [hd, deckEquiv_apply] at hh
    exact hh
  refine { deck := deckEquiv Δ gΔ
           axis := u.axis
           isometry := u.isometry
           period := u.period
           period_pos := u.period_pos
           translates := fun t => by rw [deckEquiv_apply]; exact htrans t
           in_domain := fun _ => mem_univ _
           primitive := ?_ }
  intro δ m hm he
  let η : Δ := (deckEquiv Δ).symm δ
  have hroot : η^m = gΔ := by
    have hh := congrArg (deckEquiv Δ).symm he
    simpa only [map_pow, MulEquiv.symm_apply_apply] using hh
  have hcomm : Commute η gΔ := by rw [← hroot]; exact Commute.self_pow η m
  obtain ⟨q, hq⟩ := exists_shift_of_commute Δ gΔ η u.axis u.isometry u.period
    u.period_pos htrans hcomm
  have hηU : η • u.axis 0 ∈ cutComponent Δ F z := by
    change (η : SL(2, ℝ)) • u.axis 0 ∈ _
    rw [hq]
    exact hU (mem_range_self _)
  have hηmem := mem_pieceStabilizer_of_point Δ F z η (u.axis 0) (hU (mem_range_self 0)) hηU
  let ηΓ : Γ := ⟨η, Subgroup.mem_map.mpr ⟨η, hηmem, rfl⟩⟩
  apply u.primitive (deckEquiv Γ ηΓ) m hm
  rw [← map_pow, hd]
  apply congrArg (deckEquiv Γ)
  apply Subtype.ext
  exact congrArg (fun d : Δ => (d : SL(2, ℝ))) hroot

end WP.Geometry.HyperbolicModel.FiniteCut
