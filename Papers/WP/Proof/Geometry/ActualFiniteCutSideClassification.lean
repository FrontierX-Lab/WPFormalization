import Papers.WP.Proof.Geometry.RelativePhysicalChordNoTie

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

/-- Same actual cycle: every side has real metric interior, physical versus seam is
exactly the original selected label kind, and every nonunit tied matrix is the unique
selected actual seam matrix. Whole chords keep their ideal endpoints separately. -/
theorem exists_actual_relative_side_classification :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hc : klein o ∈ interior (affineRegion ℓ),
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        closure (klein '' D) = affineRegion ℓ ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hc) ∧
        convexHull ℝ (range (orderedAffineVertex ℓ (klein o) hc)) = closure (klein '' D) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧
            affineContact ℓ (label i) = segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))) ∧
          (∀ i, ∃ x : ℍ, klein x ∈ openSegment ℝ (orderedAffineVertex ℓ (klein o) hc i)
            (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))) ∧
          ∀ i (x : ℍ), klein x ∈ openSegment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) →
            x ∈ D ∧
            (x ∈ frontier C ↔ ∃ t : T, label i = .inr t) ∧
            (x ∈ cutComponent Δ F z ↔ ∃ a : G, label i = .inl a) ∧
            ∀ γ : Γ, γ ≠ 1 →
              (dist x o = dist x (γ • o) ↔ ∃ a : G, label i = .inl a ∧ γ = a.val) := by
  classical
  obtain ⟨G, hG, ℓ, hc, hseam, hphys, _hcompact, hclosure, hn, _hinj, _hmono, _hrange,
    hhull, hcycle, hadj, hnorm, hpoint, label, hlabelInj, hlabel⟩ :=
    exists_actual_relative_strict_cycle Δ F z hz hf hs hd
  let p := orderedAffineVertex ℓ (klein o) hc
  let next := finRotate (affineVertices ℓ).card
  have hp (i) : p i ∈ affineRegion ℓ := (orderedAffineVertex_extreme ℓ (klein o) hc i).1
  have hzero (i) (w) (hw : w ∈ segment ℝ (p i) (p (next i))) : ℓ (label i) w = 0 := by
    have hm : w ∈ affineContact ℓ (label i) := by rw [(hlabel i).2]; exact hw
    exact hm.2
  have hxD (i) (x : ℍ) (hx : klein x ∈ openSegment ℝ (p i) (p (next i))) : x ∈ D := by
    apply (hpoint x).mpr
    rw [hhull, hclosure]
    exact (convex_affineRegion ℓ).segment_subset (hp i) (hp (next i))
      (openSegment_subset_segment ℝ _ _ hx)
  have hnoTie (i) (x : ℍ) (hx : klein x ∈ openSegment ℝ (p i) (p (next i)))
      (hxb : x ∈ frontier C) (γ : Γ) (hγ : γ ≠ 1) : dist x o ≠ dist x (γ • o) :=
    physical_no_tie_on_true_closed_chord Γ C o (pieceDomain_invariant Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z)
      (component_subset_interior_domain Δ F z
        (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ℓ hclosure
      (p i) (p (next i)) (hp i) (hp (next i)) (hadj i) x hx hxb γ hγ
  have hseamTie (i) (a : G) (hi : label i = .inl a) (x : ℍ)
      (hx : klein x ∈ openSegment ℝ (p i) (p (next i))) : dist x o = dist x (a.val • o) := by
    apply (dist_eq_iff_kleinDistanceForm_zero o (a.val • o) x).mpr
    have he := hzero i (klein x) (openSegment_subset_segment ℝ _ _ hx)
    rw [hi, hseam a, kleinComparisonAffine_apply] at he
    exact he
  have hphysical (i) (x : ℍ) (hx : klein x ∈ openSegment ℝ (p i) (p (next i))) :
      x ∈ frontier C ↔ ∃ t : T, label i = .inr t := by
    constructor
    · intro hxb
      cases hi : label i with
      | inl a => exact False.elim (hnoTie i x hx hxb a.val
          (fun he => hG (he ▸ a.property)) (hseamTie i a hi x hx))
      | inr t => exact ⟨t, rfl⟩
    · rintro ⟨t, hi⟩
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
      refine ⟨subset_closure (hxD i x hx).2, ?_⟩
      intro hxI
      rw [pieceDomain_interior_eq_component Δ F z hz] at hxI
      exact (cutComponent_subset Δ F z hxI) hxcut
  have hreal (i) : ∃ x : ℍ, klein x ∈ openSegment ℝ (p i) (p (next i)) := by
    have ha : p i ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hnorm i
    have hb : p (next i) ∈ closedBall (0 : ℂ) 1 := by
      simpa only [mem_closedBall, dist_zero_right] using hnorm (next i)
    have hm : midpoint ℝ (p i) (p (next i)) ∈ ball (0 : ℂ) 1 := by
      simpa only [interior_closedBall'] using
        (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha hb (hadj i)
          (midpoint_mem_openSegment (p i) (p (next i)))
    obtain ⟨x, he⟩ := kleinHomeomorph.surjective ⟨_, hm⟩
    have hx := congrArg Subtype.val he
    change klein x = midpoint ℝ (p i) (p (next i)) at hx
    refine ⟨x, ?_⟩
    rw [hx]
    exact midpoint_mem_openSegment (p i) (p (next i))
  refine ⟨G, hG, ℓ, hc, hseam, hphys, hclosure, hn, hcycle, hhull,
    label, hlabelInj, hlabel, hreal, ?_⟩
  intro i x hx
  refine ⟨hxD i x hx, hphysical i x hx, ?_, ?_⟩
  · constructor
    · intro hxU
      cases hi : label i with
      | inl a => exact ⟨a, rfl⟩
      | inr t =>
        have hfro := (hphysical i x hx).mpr ⟨t, hi⟩
        exact False.elim (hfro.2 (component_subset_interior_domain Δ F z hxU))
    · rintro ⟨a, hi⟩
      have hxNotF : x ∉ frontier C := by
        intro hxb
        obtain ⟨t, ht⟩ := (hphysical i x hx).mp hxb
        rw [hi] at ht
        cases ht
      have hxI : x ∈ interior C := by
        by_contra hnot
        exact hxNotF ⟨subset_closure (hxD i x hx).2, hnot⟩
      rwa [pieceDomain_interior_eq_component Δ F z hz] at hxI
  · intro γ hγ
    constructor
    · intro htie
      cases hi : label i with
      | inr t => exact False.elim (hnoTie i x hx ((hphysical i x hx).mpr ⟨t, hi⟩) γ hγ htie)
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        have hA := deck_nonpos_on_true_relative_closure Γ C o ℓ hclosure γ
        have hγends := distanceForm_zero_endpoints_of_openSegment o (γ • o)
          (p i) (p (next i)) (klein x) hx (hA _ (hp i)) (hA _ (hp (next i)))
          ((dist_eq_iff_kleinDistanceForm_zero o (γ • o) x).mp htie)
        have haends (j) (hj : p j ∈ segment ℝ (p i) (p (next i))) :
            kleinDistanceForm o (a.val • o) (p j) = 0 := by
          have he := hzero i (p j) hj
          rw [hi, hseam a, kleinComparisonAffine_apply] at he
          exact he
        exact nonunit_labels_eq_of_two_zero_endpoints Γ o γ a.val hγ
          (fun he => hG (he ▸ a.property)) (p i) (p (next i)) (hadj i) hγends.1 hγends.2
          (haends i (left_mem_segment ℝ _ _)) (haends (next i) (right_mem_segment ℝ _ _))
    · rintro ⟨a, hi, rfl⟩
      exact hseamTie i a hi x hx

/-- The existing hf-free inverse-contact law is instantiated on this SAME actual
Gamma_U/C_U/o. This is a metric contact identity, not an unproved closed cyclic mate. -/
theorem finiteCut_inv_smul_restrictedContact (γ : Γ) :
    γ⁻¹ • restrictedContact Γ C o γ = restrictedContact Γ C o γ⁻¹ :=
  inv_smul_restrictedContact Γ C o (pieceDomain_invariant Δ F z) γ

end WP.Geometry.HyperbolicModel.FiniteCut
