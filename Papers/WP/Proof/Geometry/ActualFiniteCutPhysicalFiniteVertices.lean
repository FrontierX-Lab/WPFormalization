import Papers.WP.Proof.Geometry.ActualFiniteCutPhysicalCompactLift
import Papers.WP.Proof.Geometry.ActualFiniteCutSideClassification

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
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

include hs hd in
/-- Any given genuine physical open chord closes inside the SAME real compact physical image. -/
theorem relative_physical_closed_chord_subset (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : a ≠ b)
    (hphysical : ∀ x : ℍ, klein x ∈ openSegment ℝ a b → x ∈ frontier C ∩ D) :
    segment ℝ a b ⊆ klein '' (frontier C ∩ D) := by
  have hopen : openSegment ℝ a b ⊆ klein '' (frontier C ∩ D) := by
    intro w hw
    have hwball : w ∈ ball (0 : ℂ) 1 := by
      have ha' : a ∈ closedBall (0 : ℂ) 1 := by
        simpa only [mem_closedBall, dist_zero_right] using ha
      have hb' : b ∈ closedBall (0 : ℂ) 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hb
      simpa only [interior_closedBall'] using
        (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha' hb' hab hw
    obtain ⟨x, hx⟩ := kleinHomeomorph.surjective ⟨w, hwball⟩
    have he : klein x = w := congrArg Subtype.val hx
    refine ⟨x, hphysical x ?_, he⟩
    rwa [he]
  intro w hw
  exact closure_minimal hopen (relative_physical_klein_compact Δ F z hz hf hs hd).isClosed
    (segment_subset_closure_openSegment hw)

include hs hd in
/-- This universal interface consumes a caller's one given cycle and label/classification tuple.
It selects no second polygon, and requires no Wanted compact lift or endpoint theorem. -/
theorem relative_physical_cycle_finite_vertices {n : ℕ} {α β : Type*}
    (p : Fin n → ℂ) (label : Fin n → α ⊕ β)
    (hnorm : ∀ i, ‖p i‖ ≤ 1) (hadj : ∀ i, p i ≠ p (finRotate n i))
    (hclass : ∀ i (x : ℍ), klein x ∈ openSegment ℝ (p i) (p (finRotate n i)) →
      x ∈ D ∧ (x ∈ frontier C ↔ ∃ t : β, label i = .inr t)) :
    ∀ i, (∃ t : β, label i = .inr t) →
      segment ℝ (p i) (p (finRotate n i)) ⊆ klein '' (frontier C ∩ D) ∧
      segment ℝ (p i) (p (finRotate n i)) ⊆
        klein '' relativeFiniteCutCoreLift Δ F z hz hf ∧
      ‖p i‖ < 1 ∧ ‖p (finRotate n i)‖ < 1 := by
  intro i hi
  have hchord := relative_physical_closed_chord_subset Δ F z hz hf hs hd
    (p i) (p (finRotate n i)) (hnorm i) (hnorm _) (hadj i) (by
      intro x hx
      have h := hclass i x hx
      exact ⟨h.2.mpr hi, h.1⟩)
  refine ⟨hchord, hchord.trans (relative_physical_klein_subset_core Δ F z hz hf), ?_, ?_⟩
  · obtain ⟨x, _, hx⟩ := hchord (left_mem_segment ℝ _ _)
    rw [← hx]
    exact klein_norm_lt_one x
  · obtain ⟨x, _, hx⟩ := hchord (right_mem_segment ℝ _ _)
    rw [← hx]
    exact klein_norm_lt_one x

/-- The normal root selects the original side-classification tuple once and appends the
universal finite-physical-vertex conclusion on that SAME tuple, retaining every old field. -/
theorem exists_actual_relative_side_classification_finite_physical_vertices :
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
          (∀ i (x : ℍ), klein x ∈ openSegment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) →
            x ∈ D ∧
            (x ∈ frontier C ↔ ∃ t : T, label i = .inr t) ∧
            (x ∈ cutComponent Δ F z ↔ ∃ a : G, label i = .inl a) ∧
            ∀ γ : Γ, γ ≠ 1 →
              (dist x o = dist x (γ • o) ↔ ∃ a : G, label i = .inl a ∧ γ = a.val)) ∧
          ∀ i, (∃ t : T, label i = .inr t) →
            segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
                (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) ⊆
              klein '' (frontier C ∩ D) ∧
            segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
                (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) ⊆
              klein '' relativeFiniteCutCoreLift Δ F z hz hf ∧
            ‖orderedAffineVertex ℓ (klein o) hc i‖ < 1 ∧
              ‖orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)‖ < 1 := by
  classical
  obtain ⟨G, hG, ℓ, hc, hseam, hphys, hclosure, hn, hcycle, hhull,
    label, hinj, hcontact, hreal, hclass⟩ :=
    exists_actual_relative_side_classification Δ F z hz hf hs hd
  have hball : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hclosure]
    apply closure_minimal ?_ isClosed_closedBall
    rintro w ⟨x, _, rfl⟩
    simpa only [mem_closedBall, dist_zero_right] using (klein_norm_lt_one x).le
  have hcompact : IsCompact (affineRegion ℓ) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_affineRegion ℓ) hball
  have hnorm (i) : ‖orderedAffineVertex ℓ (klein o) hc i‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hball (orderedAffineVertex_extreme ℓ (klein o) hc i).1
  refine ⟨G, hG, ℓ, hc, hseam, hphys, hclosure, hn, hcycle, hhull,
    label, hinj, hcontact, hreal, hclass, ?_⟩
  exact relative_physical_cycle_finite_vertices Δ F z hz hf hs hd
    (orderedAffineVertex ℓ (klein o) hc) label hnorm
    (orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hc) (by
      intro i x hx
      have h := hclass i x hx
      exact ⟨h.1, h.2.1⟩)

end WP.Geometry.HyperbolicModel.FiniteCut
