import Papers.WP.Proof.Geometry.RelativeVertexFiberInvariance

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan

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

/-- The real orbit fiber is EXACTLY a fiber of the same original actual AreaQ projection. -/
theorem relativePointFiber_actualQ_iff (x y : D) :
    y.val ∈ relativePointFiber Γ C o x.val ↔
      (finiteCutQuotientSurface Δ hf F hs hd z hz).project y.val =
        (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val := by
  constructor
  · intro hy
    apply Subtype.ext
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y y.property.2,
      finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x x.property.2]
    exact hy.2
  · intro hy
    refine ⟨y.property, ?_⟩
    have he := congrArg Subtype.val hy
    rwa [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y y.property.2,
      finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x x.property.2] at he

/-- Exact original ALL-Gamma interior/open-side fibers, plus finite genuine-H vertex
fibers and their extreme invariance. Vertex seam-chain generation is NOT a premise or claim. -/
theorem exists_actual_relative_stratified_point_fibers :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hc : klein o ∈ interior (affineRegion ℓ),
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        closure (klein '' D) = affineRegion ℓ ∧
        3 ≤ (affineVertices ℓ).card ∧ StrictConvexCycle (orderedAffineVertex ℓ (klein o) hc) ∧
        (∀ x : D, (relativePointFiber Γ C o x.val).Finite) ∧
        (∀ x : D, x.val ∈ interior D → relativePointFiber Γ C o x.val = {x.val}) ∧
        (∀ x y : D, y.val ∈ relativePointFiber Γ C o x.val →
          (klein x ∈ (affineRegion ℓ).extremePoints ℝ ↔
            klein y ∈ (affineRegion ℓ).extremePoints ℝ)) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))) ∧
          ∃ mate : Fin (affineVertices ℓ).card → Fin (affineVertices ℓ).card,
            Function.Involutive mate ∧ (∀ i t, label i = .inr t → mate i = i) ∧
            ∀ i (x : ℍ), klein x ∈ openSegment ℝ (orderedAffineVertex ℓ (klein o) hc i)
                (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) →
              x ∈ D ∧
              (∀ t, label i = .inr t → relativePointFiber Γ C o x = {x}) ∧
              ∀ a, label i = .inl a → relativePointFiber Γ C o x = {x, a.val⁻¹ • x} ∧
                klein (a.val⁻¹ • x) ∈
                  openSegment ℝ (orderedAffineVertex ℓ (klein o) hc (mate i))
                    (orderedAffineVertex ℓ (klein o) hc
                      (finRotate (affineVertices ℓ).card (mate i))) := by
  classical
  obtain ⟨G, hG, ℓ, hc, hseam, hphys, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, mate, hinvol, hfixed, hmate⟩ :=
    exists_actual_relative_side_mates Δ F z hz hf hs hd
  let p := orderedAffineVertex ℓ (klein o) hc
  let next := finRotate (affineVertices ℓ).card
  have hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ := by
    have hpre := klein_chart_openEmbedding.isOpenMap.preimage_closure_image klein_injective
      continuous_klein D (fundamentalDomain_closed Γ C o (pieceDomain_closed Δ F z))
    intro x
    constructor
    · intro hx
      rw [← hclosure]
      exact subset_closure ⟨x, hx, rfl⟩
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
  have hp (i) : p i ∈ affineRegion ℓ := (orderedAffineVertex_extreme ℓ (klein o) hc i).1
  have hadj := orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hc
  have hzero (i) (w) (hw : w ∈ segment ℝ (p i) (p (next i))) : ℓ (label i) w = 0 := by
    have hh : w ∈ affineContact ℓ (label i) := by rw [(hlabel i).2]; exact hw
    exact hh.2
  have hvertex (x y : D) (hy : y.val ∈ relativePointFiber Γ C o x.val) :
      klein x ∈ (affineRegion ℓ).extremePoints ℝ ↔ klein y ∈ (affineRegion ℓ).extremePoints ℝ := by
    apply relative_vertex_projection_fiber_invariant Γ C o (pieceDomain_invariant Δ F z)
      ℓ hclosure hpoint hsub x y
    exact Subtype.ext hy.2.symm
  refine ⟨G, hG, ℓ, hc, hseam, hphys, hclosure, hn, hcycle,
    (relativePointFiber_finite Γ C o (pieceDomain_invariant Δ F z)),
    (relativePointFiber_eq_singleton_of_interior Γ C o (pieceDomain_invariant Δ F z)),
    hvertex, label, hlabelInj, hlabel, mate, hinvol, hfixed, ?_⟩
  intro i x hx
  have hxP : klein x ∈ affineRegion ℓ := (convex_affineRegion ℓ).segment_subset
    (hp i) (hp (next i)) (openSegment_subset_segment ℝ _ _ hx)
  have hxD := (hpoint x).mpr hxP
  let X : D := ⟨x, hxD⟩
  refine ⟨hxD, ?_, ?_⟩
  · intro t hi
    obtain ⟨c, _hcF, δ, hδ, hform⟩ := hphys t
    have he := hzero i (klein x) (openSegment_subset_segment ℝ _ _ hx)
    rw [hi, hform] at he
    have hxL : x ∈ t.val := by
      rw [hδ, axisLift_eq_normalized]
      exact (boundaryAxisAffine_zero_iff (liftFrame Δ c δ) x).mp
        ((centerOrientedAffine_zero _ _ _).mp he)
    have hLF := ((mem_relativePhysicalSupportLines Δ F z hz hf hs hd t.val).mp t.property).1
    have hxcut : x ∈ upstairsCut Δ F := by
      rw [upstairsCut_eq_union]
      exact mem_iUnion.mpr ⟨t.val, mem_iUnion.mpr ⟨hLF, hxL⟩⟩
    have hxb : x ∈ frontier C := by
      refine ⟨subset_closure hxD.2, ?_⟩
      intro hxI
      rw [pieceDomain_interior_eq_component Δ F z hz] at hxI
      exact (cutComponent_subset Δ F z hxI) hxcut
    apply relativePointFiber_eq_singleton_of_no_nonunit_tie Γ C o (pieceDomain_invariant Δ F z) X
    exact fun γ hγ => physical_no_tie_on_true_closed_chord Γ C o
      (pieceDomain_invariant Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
      (component_subset_interior_domain Δ F z
        (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ℓ hclosure
      (p i) (p (next i)) (hp i) (hp (next i)) (hadj i) x hx hxb γ hγ
  · intro a hi
    have ha : a.val ≠ 1 := fun he => hG (he ▸ a.property)
    have haZero (w) (hw : w ∈ segment ℝ (p i) (p (next i))) :
        kleinDistanceForm o (a.val • o) w = 0 := by
      have he := hzero i w hw
      rw [hi, hseam a, kleinComparisonAffine_apply] at he
      exact he
    have htie := (dist_eq_iff_kleinDistanceForm_zero o (a.val • o) x).mpr
      (haZero _ (openSegment_subset_segment ℝ _ _ hx))
    have hunique (γ : Γ) (hγ : γ ≠ 1) (ht : dist x o = dist x (γ • o)) : γ = a.val := by
      have hA := deck_nonpos_on_true_relative_closure Γ C o ℓ hclosure γ
      have he := distanceForm_zero_endpoints_of_openSegment o (γ • o) (p i) (p (next i))
        (klein x) hx (hA _ (hp i)) (hA _ (hp (next i)))
        ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp ht)
      exact nonunit_labels_eq_of_two_zero_endpoints Γ o γ a.val hγ ha
        (p i) (p (next i)) (hadj i) he.1 he.2
        (haZero _ (left_mem_segment ℝ _ _)) (haZero _ (right_mem_segment ℝ _ _))
    refine ⟨relativePointFiber_eq_pair_of_unique_nonunit_tie Γ C o
      (pieceDomain_invariant Δ F z) X a.val ha htie hunique, ?_⟩
    obtain ⟨_hne, _b, _hb, _hba, himage⟩ := hmate i a hi
    have hxContact : x ∈ restrictedContact Γ C o a.val := ⟨hxD.2, hxD.1, htie⟩
    have hxNon : klein x ∉ (affineRegion ℓ).extremePoints ℝ := fun h =>
      (openSegment_disjoint_extremes _ (hp i) (hp (next i)) (hadj i)).le_bot ⟨hx, h⟩
    have hyNon := nonextreme_inv_contact_of_true_closure Γ C o (pieceDomain_invariant Δ F z)
      ℓ hclosure hpoint hsub X a.val hxContact hxNon
    have hySeg : klein (a.val⁻¹ • x) ∈ segment ℝ (p (mate i)) (p (next (mate i))) := by
      rw [← himage]
      exact ⟨klein x, openSegment_subset_segment ℝ _ _ hx, kleinAction_klein _ _⟩
    apply mem_openSegment_of_ne_left_right ?_ ?_ hySeg
    · intro he
      exact hyNon (he ▸ orderedAffineVertex_extreme ℓ (klein o) hc (mate i))
    · intro he
      exact hyNon (he ▸ orderedAffineVertex_extreme ℓ (klein o) hc (next (mate i)))

end WP.Geometry.HyperbolicModel.FiniteCut
