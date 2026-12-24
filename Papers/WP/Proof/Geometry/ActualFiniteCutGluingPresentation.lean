import Papers.WP.Proof.Geometry.RealVertexSeamGeneration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.CircularSectors WP.Geometry.CyclicBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

include hInv hc hclosure hpoint hsub hcompact hconv ho hgeo in
/-- The WHOLE actual real-point orbit fiber is exactly the equivalence relation generated
by entire genuine cyclic seam contacts. Ideal endpoints are never quotient points. -/
theorem real_projection_iff_cyclic_side_eqvGen (x y : fundamentalDomain Γ C o) :
    fundamentalProjection Γ C o x = fundamentalProjection Γ C o y ↔
      EqvGen (realCyclicSideStep Γ C o f hcenter) x y := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · intro hp
    by_cases hx : klein x ∈ (affineRegion f).extremePoints ℝ
    · have h := (real_vertex_projection_iff_endpoint_eqvGen Γ C o hInv f hcenter hclosure
        hpoint hsub hcompact hc hconv ho hgeo x y hx).mp hp
      clear hx hp
      induction h with
      | rel a b hab => exact EqvGen.rel _ _ (realSeamEndpointStep_side Γ C o f hcenter hab)
      | refl => exact EqvGen.refl _
      | symm _ _ _ ih => exact EqvGen.symm _ _ ih
      | trans _ _ _ _ _ hab hbc => exact EqvGen.trans _ _ _ hab hbc
    · obtain ⟨a, ha, hy⟩ := (fundamental_projection_fiber_contact Γ C o hInv x y).mp hp
      by_cases ha1 : a = 1
      · have he : y = x := Subtype.ext (by simpa only [ha1, inv_one, one_smul] using hy)
        subst y; exact EqvGen.refl _
      · have hzero := (dist_eq_iff_kleinDistanceForm_zero o (a • o) x).mp ha.2.2
        have hle := deck_nonpos_on_true_relative_closure Γ C o f hclosure a
        have hxP := (hpoint x).mp x.property
        have hfront : klein x ∈ frontier (affineRegion f) :=
          supporting_zero_mem_frontier _ (kleinComparisonAffine o (a • o))
            (contact_comparison_effective Γ o a ha1 (klein x) hzero) hle hxP hzero
        rw [true_faces_frontier_cover f hcompact] at hfront
        obtain ⟨e, he⟩ := mem_iUnion.mp (hfront.resolve_left hx)
        obtain ⟨i, hi⟩ := cyclicTrueFace_surjective f hcompact (klein o) hcenter e
        have hopen : klein x ∈ openSegment ℝ (orderedAffineVertex f (klein o) hcenter i)
            (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) := by
          rw [← cyclicTrueFace_open_eq (o := o) (f := f) (hcompact := hcompact)
            (hcenter := hcenter) i, hi]
          exact he
        have hzeros := distanceForm_zero_endpoints_of_openSegment o (a • o) _ _ (klein x)
          hopen (hle _ (orderedAffineVertex_extreme f (klein o) hcenter i).1)
          (hle _ (orderedAffineVertex_extreme f (klein o) hcenter
            (finRotate (affineVertices f).card i)).1) hzero
        exact EqvGen.rel _ _ ⟨i, a, ha1,
          real_contact_eq_cyclic_chord Γ C o f hcenter hclosure hcompact i a ha1
            hzeros.1 hzeros.2, openSegment_subset_segment ℝ _ _ hopen, hy⟩
  · intro h
    induction h with
    | rel a b hab => exact realCyclicSideStep_projection Γ C o f hcenter hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.CircularSectors WP.Geometry.CyclicBoundary

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The SAME original AreaQ and original real orbit projection have identical fibers. -/
lemma actualQ_eq_iff_fundamentalProjection (x y : D) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val =
      (finiteCutQuotientSurface Δ hf F hs hd z hz).project y.val ↔
        fundamentalProjection Γ C o x = fundamentalProjection Γ C o y := by
  constructor
  · intro h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    rwa [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x x.property.2,
      finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y y.property.2] at he
  · intro h
    apply Subtype.ext
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x x.property.2,
      finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y y.property.2]
    exact congrArg Subtype.val h

/-- A full REAL pointwise gluing presentation of SAME actual Q by the SAME true cyclic
seam matrix labels; no ideal point is included, and no wanted generation field is used. -/
theorem exists_actual_relative_gluing_presentation :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hcenter : klein o ∈ interior (affineRegion ℓ),
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        closure (klein '' D) = affineRegion ℓ ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hcenter) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) ∧
          (∀ i a, label i = .inl a → closedRelativeDeckContact Γ o ℓ a.val =
            segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) ∧
          (∀ x y : D, realCyclicSideStep Γ C o ℓ hcenter x y ↔
            ∃ i, ∃ a : G, label i = .inl a ∧
              klein x ∈ segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
                (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i)) ∧
              y.val = a.val⁻¹ • x.val) ∧
          (∀ x y : D, klein x ∈ (affineRegion ℓ).extremePoints ℝ →
            ((finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val =
              (finiteCutQuotientSurface Δ hf F hs hd z hz).project y.val ↔
                EqvGen (realSeamEndpointStep Γ C o ℓ hcenter) x y)) ∧
          ∀ x y : D, (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val =
            (finiteCutQuotientSurface Δ hf F hs hd z hz).project y.val ↔
              EqvGen (realCyclicSideStep Γ C o ℓ hcenter) x y := by
  classical
  obtain ⟨G, hG, ℓ, hcenter, hseam, hphysical, hclosure, hn, hcycle, _hhull,
    label, hlabelInj, hlabel, hreal, hclass⟩ :=
    exists_actual_relative_side_classification Δ F z hz hf hs hd
  have hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ := by
    have hpre := klein_chart_openEmbedding.isOpenMap.preimage_closure_image klein_injective
      continuous_klein D (fundamentalDomain_closed Γ C o (pieceDomain_closed Δ F z))
    intro x
    constructor
    · intro hx; rw [← hclosure]; exact subset_closure ⟨x, hx, rfl⟩
    · intro hx
      have hp : x ∈ klein ⁻¹' closure (klein '' D) := hclosure.symm ▸ hx
      rwa [hpre] at hp
  have hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hclosure]
    apply closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨x, _hx, rfl⟩
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  have hcompact : IsCompact (affineRegion ℓ) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_affineRegion ℓ) hsub
  have ho : o ∈ interior C := component_subset_interior_domain Δ F z
    (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)
  have hcontact (i) (a : G) (hi : label i = .inl a) :
      closedRelativeDeckContact Γ o ℓ a.val = segment ℝ
        (orderedAffineVertex ℓ (klein o) hcenter i)
        (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i)) := by
    rw [← (hlabel i).2]
    ext w
    simp only [closedRelativeDeckContact, affineContact, hi, hseam a, kleinComparisonAffine_apply]
  refine ⟨G, hG, ℓ, hcenter, hseam, hphysical, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, hcontact, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨i, a, ha, he, hx, hy⟩
      obtain ⟨w, hw⟩ := hreal i
      have hzero : kleinDistanceForm o (a • o) (klein w) = 0 := by
        have hm : klein w ∈ closedRelativeDeckContact Γ o ℓ a := by
          rw [he]; exact openSegment_subset_segment ℝ _ _ hw
        exact hm.2
      obtain ⟨b, hb, hab⟩ := ((hclass i w hw).2.2.2 a ha).mp
        ((dist_eq_iff_kleinDistanceForm_zero o (a • o) w).mpr hzero)
      exact ⟨i, b, hb, hx, hab ▸ hy⟩
    · rintro ⟨i, a, hi, hx, hy⟩
      exact ⟨i, a.val, fun he => hG (he ▸ a.property), hcontact i a hi, hx, hy⟩
  · intro x y hx
    rw [actualQ_eq_iff_fundamentalProjection Δ F z hz hf hs hd x y]
    exact real_vertex_projection_iff_endpoint_eqvGen Γ C o (pieceDomain_invariant Δ F z)
      ℓ hcenter hclosure hpoint hsub hcompact (pieceDomain_closed Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z) ho
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) x y hx
  · intro x y
    rw [actualQ_eq_iff_fundamentalProjection Δ F z hz hf hs hd x y]
    exact real_projection_iff_cyclic_side_eqvGen Γ C o (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) ℓ hcenter hclosure hpoint hsub hcompact
      (pieceDomain_geodesicallyConvex Δ F z) ho
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) x y

end WP.Geometry.HyperbolicModel.FiniteCut
