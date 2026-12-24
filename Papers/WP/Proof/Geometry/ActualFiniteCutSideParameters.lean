import Papers.WP.Proof.Geometry.RelativeSeamEndpointOrientation
import Papers.WP.Proof.Geometry.ProjectiveReverseInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval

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

/-- Same actual mate: genuine endpoint swap and STRICTLY order-reversing projective
interval homeomorphism with the true denominator weights, never a false linear 1-t formula. -/
theorem exists_actual_relative_side_parameters :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hc : klein o ∈ interior (affineRegion ℓ),
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        closure (klein '' D) = affineRegion ℓ ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hc) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
              (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))) ∧
          ∃ mate : Fin (affineVertices ℓ).card → Fin (affineVertices ℓ).card,
            Function.Involutive mate ∧
            (∀ i t, label i = .inr t → mate i = i) ∧
            ∀ i a, label i = .inl a → mate i ≠ i ∧ ∃ b : G,
              label (mate i) = .inl b ∧ b.val = a.val⁻¹ ∧
              let p := orderedAffineVertex ℓ (klein o) hc
              let next := finRotate (affineVertices ℓ).card
              let g := Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))
              kleinAction g '' segment ℝ (p i) (p (next i)) =
                segment ℝ (p (mate i)) (p (next (mate i))) ∧
              kleinAction g (p i) = p (next (mate i)) ∧
              kleinAction g (p (next i)) = p (mate i) ∧
              ∃ Φ : I ≃ₜ I, StrictAnti Φ ∧ Φ 0 = 1 ∧ Φ 1 = 0 ∧
                (∀ t : I, (Φ t : ℝ) = reverseChordWeight
                  (kleinActionDenom g (p i)) (kleinActionDenom g (p (next i))) t) ∧
                ∀ t : I, kleinAction g (AffineMap.lineMap (p i) (p (next i)) (t : ℝ)) =
                  AffineMap.lineMap (p (mate i)) (p (next (mate i))) (Φ t : ℝ) := by
  classical
  obtain ⟨G, hG, ℓ, hc, hseam, hphysical, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, mate, hinvol, hfixed, hmate⟩ :=
    exists_actual_relative_side_mates Δ F z hz hf hs hd
  have hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hclosure]
    apply closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨x, _hx, rfl⟩
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  have hcompact : IsCompact (affineRegion ℓ) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_affineRegion ℓ) hsub
  let p := orderedAffineVertex ℓ (klein o) hc
  let next := finRotate (affineVertices ℓ).card
  have hnorm (k) : ‖p k‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme ℓ (klein o) hc k).1
  refine ⟨G, hG, ℓ, hc, hseam, hphysical, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, mate, hinvol, hfixed, ?_⟩
  intro i a hi
  obtain ⟨hne, b, hb, hba, himage⟩ := hmate i a hi
  have ha : a.val ≠ 1 := fun he => hG (he ▸ a.property)
  have hzero (w) (hw : w ∈ segment ℝ (p i) (p (next i))) :
      kleinDistanceForm o (a.val • o) w = 0 := by
    have hm : w ∈ affineContact ℓ (label i) := by rw [(hlabel i).2]; exact hw
    have hz' := hm.2
    rw [hi, hseam a, kleinComparisonAffine_apply] at hz'
    exact hz'
  have hep := relative_seam_endpoints_reverse Γ o ℓ hcompact hc hsub i (mate i) a.val ha
    (hzero _ (left_mem_segment ℝ _ _)) (hzero _ (right_mem_segment ℝ _ _)) himage
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))
  let A := kleinActionDenom g (p i)
  let B := kleinActionDenom g (p (next i))
  have hA : 0 < A := kleinActionDenom_pos_closed g (p i) (hnorm i)
  have hB : 0 < B := kleinActionDenom_pos_closed g (p (next i)) (hnorm (next i))
  let Φ := projectiveReverseInterval A B hA hB
  refine ⟨hne, b, hb, hba, himage, hep.1, hep.2, Φ,
    projectiveReverseInterval_strictAnti A B hA hB,
    (projectiveReverseInterval_endpoints A B hA hB).1,
    (projectiveReverseInterval_endpoints A B hA hB).2, (fun _ => rfl), ?_⟩
  intro t
  have hh := kleinAction_reversed_lineMap g (p i) (p (next i)) (hnorm i) (hnorm (next i)) t
  rw [hep.1, hep.2] at hh
  exact hh

end WP.Geometry.HyperbolicModel.FiniteCut
