import Papers.WP.Proof.Geometry.CyclicOriginalSupportLabels
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinVertexHull

noncomputable section
set_option backward.isDefEq.respectTransparency false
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
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The same actual mixed ideal/finite region supplies its TRUE strict cyclic extreme
polygon and original active side labels. Supports are not enumerated as if they were edges. -/
theorem exists_actual_relative_strict_cycle :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hc : klein o ∈ interior (affineRegion ℓ),
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ i : T, ∃ c ∈ F, ∃ δ : Δ, i.val = axisLift Δ c δ ∧
          ℓ (.inr i) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        IsCompact (affineRegion ℓ) ∧
        closure (klein '' D) = affineRegion ℓ ∧
        3 ≤ (affineVertices ℓ).card ∧
        Function.Injective (orderedAffineVertex ℓ (klein o) hc) ∧
        StrictMono (fun i => (orderedAffineVertex ℓ (klein o) hc i - klein o).arg) ∧
        range (orderedAffineVertex ℓ (klein o) hc) = (affineRegion ℓ).extremePoints ℝ ∧
        convexHull ℝ (range (orderedAffineVertex ℓ (klein o) hc)) = closure (klein '' D) ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hc) ∧
        (∀ i, orderedAffineVertex ℓ (klein o) hc i ≠ orderedAffineVertex ℓ (klein o) hc
          (finRotate (affineVertices ℓ).card i)) ∧
        (∀ i, ‖orderedAffineVertex ℓ (klein o) hc i‖ ≤ 1) ∧
        (∀ x : ℍ, x ∈ D ↔ klein x ∈
          convexHull ℝ (range (orderedAffineVertex ℓ (klein o) hc))) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          ∀ i, (ℓ (label i)).contLinear ≠ 0 ∧
            affineContact ℓ (label i) = segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) := by
  classical
  obtain ⟨G, hG, ℓ, hseam, hphysical, _hsupport, hstrict, _himage, hclosure, hsub,
    hcompact, hhull, _hideal, _hfinite, hpoint⟩ :=
    exists_actual_relative_finite_vertex_hull Δ F z hz hf hs hd
  have hc := center_interior_affineRegion_of_strict ℓ (klein o) hstrict
  have hrange := orderedAffineVertex_range ℓ (klein o) hc
  refine ⟨G, hG, ℓ, hc, hseam, hphysical, hcompact, hclosure,
    three_le_affineVertices ℓ hcompact (klein o) hc,
    orderedAffineVertex_injective ℓ (klein o) hc,
    orderedAffineVertex_arg_strictMono ℓ (klein o) hc,
    hrange.trans (coe_affineVertices ℓ), ?_,
    orderedAffineVertex_strictConvexCycle ℓ hcompact (klein o) hc,
    orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hc, ?_, ?_,
    exists_cyclic_original_support_labels ℓ hcompact (klein o) hc⟩
  · rw [hrange]
    exact hhull
  · intro i
    have hi := hsub (orderedAffineVertex_extreme ℓ (klein o) hc i).1
    simpa only [mem_closedBall, dist_zero_right] using hi
  · intro x
    rw [hrange]
    exact hpoint x

end WP.Geometry.HyperbolicModel.FiniteCut
