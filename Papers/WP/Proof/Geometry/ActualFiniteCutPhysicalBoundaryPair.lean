import Papers.WP.Proof.Geometry.RealKleinPhysicalBoundaryPair
import Papers.WP.Proof.Geometry.ActualFiniteCutPhysicalFiniteVertices

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology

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

/-- Open-side physical classification for a CALLER'S ONE actual topology family.
Only original support recipes are assumed; no physical image or pair conclusion is a field. -/
theorem actual_topology_family_open_physical_classification
    (G : Finset Γ) (hG : 1 ∉ G) (ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ)
    (hcenter : klein o ∈ interior (affineRegion ℓ))
    (hclosure : closure (klein '' D) = affineRegion ℓ)
    (hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ)
    (hcompact : IsCompact (affineRegion ℓ))
    (hseam : ∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o))
    (hphysical : ∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
      ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z))
    (label : Fin (affineVertices ℓ).card → G ⊕ T)
    (hlabel : ∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
      segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
        (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) :
    ∀ i (x : ℍ), klein x ∈ openSegment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
      (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i)) →
        x ∈ D ∧ (x ∈ frontier C ↔ ∃ t : T, label i = .inr t) := by
  intro i x hx
  let p := orderedAffineVertex ℓ (klein o) hcenter
  let next := finRotate (affineVertices ℓ).card
  have hxClosed : klein x ∈ segment ℝ (p i) (p (next i)) :=
    openSegment_subset_segment ℝ _ _ hx
  have hxD : x ∈ D := (hpoint x).mpr ((convex_affineRegion ℓ).segment_subset
    (orderedAffineVertex_extreme ℓ (klein o) hcenter i).1
    (orderedAffineVertex_extreme ℓ (klein o) hcenter (next i)).1 hxClosed)
  have hxzero : ℓ (label i) (klein x) = 0 := by
    have hm : klein x ∈ affineContact ℓ (label i) := by rw [(hlabel i).2]; exact hxClosed
    exact hm.2
  refine ⟨hxD, ?_, ?_⟩
  · intro hxF
    cases hi : label i with
    | inr t => exact ⟨t, rfl⟩
    | inl a =>
      have ha : a.val ≠ 1 := fun he => hG (he ▸ a.property)
      have htie : dist x o = dist x (a.val • o) := by
        apply (dist_eq_iff_kleinDistanceForm_zero o (a.val • o) x).mpr
        rw [hi, hseam a, kleinComparisonAffine_apply] at hxzero
        exact hxzero
      exact False.elim (physical_no_tie_on_true_closed_chord Γ C o
        (pieceDomain_invariant Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
        (component_subset_interior_domain Δ F z
          (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
        (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ℓ hclosure
        (p i) (p (next i)) (orderedAffineVertex_extreme ℓ (klein o) hcenter i).1
        (orderedAffineVertex_extreme ℓ (klein o) hcenter (next i)).1
        (orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hcenter i) x hx hxF a.val ha htie)
  · rintro ⟨t, hi⟩
    obtain ⟨c, _hcF, δ, hδ, hform⟩ := hphysical t
    rw [hi, hform] at hxzero
    have hxL : x ∈ t.val := by
      rw [hδ, axisLift_eq_normalized]
      exact (boundaryAxisAffine_zero_iff (liftFrame Δ c δ) x).mp
        ((centerOrientedAffine_zero _ _ _).mp hxzero)
    have hLF := ((mem_relativePhysicalSupportLines Δ F z hz hf hs hd t.val).mp t.property).1
    have hxcut : x ∈ upstairsCut Δ F := by
      rw [upstairsCut_eq_union]
      exact mem_iUnion.mpr ⟨t.val, mem_iUnion.mpr ⟨hLF, hxL⟩⟩
    refine ⟨subset_closure hxD.2, ?_⟩
    intro hxI
    rw [pieceDomain_interior_eq_component Δ F z hz] at hxI
    exact (cutComponent_subset Δ F z hxI) hxcut

/-- ONE original topology producer, same cycle/labels/H/Q, now a genuine physical PAIR
homeomorphism; whole free chords are real and stay in SAME compact core lift. -/
theorem exists_actual_relative_physical_boundary_pair :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hcenter : klein o ∈ interior (affineRegion ℓ),
      ∃ hclosure : closure (klein '' D) = affineRegion ℓ,
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hcenter) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) ∧
          ∃ hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ,
          ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
          ∃ hcompact : IsCompact (affineRegion ℓ),
          ∃ H : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter) ≃ₜ
              (finiteCutQuotientSurface Δ hf F hs hd z hz).Point,
            H = realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
              (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hsub hcompact
              (pieceDomain_geodesicallyConvex Δ F z)
              (component_subset_interior_domain Δ F z
                (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
              (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ∧
            (∀ w : realKleinRegion ℓ,
              H (Quotient.mk (realKleinSideGluingSetoid Γ o ℓ hcenter) w) =
                (finiteCutQuotientSurface Δ hf F hs hd z hz).project
                  ((realKleinDomainHomeomorph Γ C o ℓ hpoint).symm w).val) ∧
            (∀ i, (∃ t : T, label i = .inr t) →
              let p := orderedAffineVertex ℓ (klein o) hcenter
              let next := finRotate (affineVertices ℓ).card
              segment ℝ (p i) (p (next i)) ⊆ klein '' (frontier C ∩ D) ∧
              segment ℝ (p i) (p (next i)) ⊆
                klein '' relativeFiniteCutCoreLift Δ F z hz hf ∧
              ‖p i‖ < 1 ∧ ‖p (next i)‖ < 1) ∧
            ∀ q : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter),
              q ∈ kleinMarkedFreeSideBoundary Γ o ℓ hcenter (fun i => ∃ t : T, label i = .inr t) ↔
                H q ∈ boundary Γ C := by
  classical
  obtain ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, _hstep, H, hH, htriangle⟩ :=
    exists_actual_relative_topological_gluing Δ F z hz hf hs hd
  have hclass := actual_topology_family_open_physical_classification Δ F z hz hf hs hd
    G hG ℓ hcenter hclosure hpoint hcompact hseam hphysical label hlabel
  let p := orderedAffineVertex ℓ (klein o) hcenter
  have hnorm (i) : ‖p i‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme ℓ (klein o) hcenter i).1
  have hfinite := relative_physical_cycle_finite_vertices Δ F z hz hf hs hd p label hnorm
    (orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hcenter) hclass
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, ?_⟩
  intro q
  rw [hH]
  exact realKleinSideGluingHomeomorph_mem_marked_boundary Γ C o ℓ hcenter
    (fun i => ∃ t : T, label i = .inr t) (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) hclosure hpoint hsub hcompact
    (pieceDomain_geodesicallyConvex Δ F z)
    (component_subset_interior_domain Δ F z
      (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (fun i x hx => (hclass i x hx).2) q

end WP.Geometry.HyperbolicModel.FiniteCut
