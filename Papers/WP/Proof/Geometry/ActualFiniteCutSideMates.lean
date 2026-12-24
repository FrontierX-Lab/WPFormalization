import Papers.WP.Proof.Geometry.RelativeContactCyclicSide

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

/-- A true mate involution on this SAME actual cyclic side directory. Physical sides
are free/fixed; every seam has a different actual inverse-matrix partner, proved by
WHOLE original inverse Klein action on complete real/ideal closed chords. -/
theorem exists_actual_relative_side_mates :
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
            ∀ i a, label i = .inl a → mate i ≠ i ∧
              ∃ b : G, label (mate i) = .inl b ∧ b.val = a.val⁻¹ ∧
                kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))) ''
                  segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
                    (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i)) =
                  segment ℝ (orderedAffineVertex ℓ (klein o) hc (mate i))
                    (orderedAffineVertex ℓ (klein o) hc
                      (finRotate (affineVertices ℓ).card (mate i))) := by
  classical
  obtain ⟨G, hG, ℓ, hc, hseam, hphysical, hclosure, hn, hcycle, _hhull,
    label, hlabelInj, hlabel, hreal, hclass⟩ :=
    exists_actual_relative_side_classification Δ F z hz hf hs hd
  let p := orderedAffineVertex ℓ (klein o) hc
  let next := finRotate (affineVertices ℓ).card
  let edge := fun i => segment ℝ (p i) (p (next i))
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
  have hadj := orderedAffineVertex_adjacent_ne ℓ hcompact (klein o) hc
  have hp (i) : p i ∈ affineRegion ℓ := (orderedAffineVertex_extreme ℓ (klein o) hc i).1
  have hcontact (i) (a : G) (hi : label i = .inl a) :
      closedRelativeDeckContact Γ o ℓ a.val = edge i := by
    change closedRelativeDeckContact Γ o ℓ a.val =
      segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
        (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))
    rw [← (hlabel i).2]
    ext w
    simp only [closedRelativeDeckContact, affineContact, hi, hseam a, kleinComparisonAffine_apply]
  have hpartner (i) (a : G) (hi : label i = .inl a) :
      ∃ j, ∃ b : G, label j = .inl b ∧ b.val = a.val⁻¹ ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))) ''
          edge i = edge j := by
    have ha : a.val ≠ 1 := fun he => hG (he ▸ a.property)
    obtain ⟨x, hx⟩ := hreal i
    have hxclass := hclass i x hx
    have hnMetric : (restrictedContact Γ C o a.val).Nonempty :=
      ⟨x, hxclass.1.2, hxclass.1.1,
        (hxclass.2.2.2 a.val ha).mpr ⟨a, hi, rfl⟩⟩
    have himage := kleinAction_image_closedRelativeDeckContact Γ C o ℓ
      (pieceDomain_invariant Δ F z) hpoint hsub a.val hnMetric
    let g := Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))
    have hsource := hcontact i a hi
    have hnontriv : (closedRelativeDeckContact Γ o ℓ a.val⁻¹).Nontrivial := by
      have haC : p i ∈ closedRelativeDeckContact Γ o ℓ a.val := by
        rw [hsource]
        exact left_mem_segment ℝ _ _
      have hbC : p (next i) ∈ closedRelativeDeckContact Γ o ℓ a.val := by
        rw [hsource]
        exact right_mem_segment ℝ _ _
      refine ⟨kleinAction g (p i), ?_, kleinAction g (p (next i)), ?_, ?_⟩
      · rw [← himage]
        exact ⟨p i, haC, rfl⟩
      · rw [← himage]
        exact ⟨p (next i), hbC, rfl⟩
      · intro he
        exact hadj i (kleinAction_injOn_closedDisk g (hsub (hp i)) (hsub (hp (next i))) he)
    obtain ⟨j, hj⟩ := nontrivial_relative_contact_is_cyclic_side Γ C o ℓ hcompact hc
      hclosure a.val⁻¹ (inv_ne_one.mpr ha) hnontriv
    obtain ⟨y, hy⟩ := hreal j
    have hyC : klein y ∈ closedRelativeDeckContact Γ o ℓ a.val⁻¹ := by
      rw [hj]
      exact openSegment_subset_segment ℝ _ _ hy
    have htie := (dist_eq_iff_kleinDistanceForm_zero o (a.val⁻¹ • o) y).mpr hyC.2
    obtain ⟨b, hb, hba⟩ := ((hclass j y hy).2.2.2 a.val⁻¹ (inv_ne_one.mpr ha)).mp htie
    refine ⟨j, b, hb, hba.symm, ?_⟩
    rw [← hsource, himage, hj]
  let R (i j) : Prop := match label i with
    | .inr _ => j = i
    | .inl a => ∃ b : G, label j = .inl b ∧ b.val = a.val⁻¹ ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))) ''
          edge i = edge j
  have hex (i) : ∃ j, R i j := by
    cases hi : label i with
    | inr t => exact ⟨i, by simp only [R, hi]⟩
    | inl a =>
      obtain ⟨j, hj⟩ := hpartner i a hi
      exact ⟨j, by simpa only [R, hi] using hj⟩
  choose mate hmate using hex
  have hfixed (i) (t : T) (hi : label i = .inr t) : mate i = i := by
    simpa only [R, hi] using hmate i
  have hseamMate (i) (a : G) (hi : label i = .inl a) :
      ∃ b : G, label (mate i) = .inl b ∧ b.val = a.val⁻¹ ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a.val⁻¹ : Γ) : SL(2, ℝ))) ''
          edge i = edge (mate i) := by
    simpa only [R, hi] using hmate i
  have hinvol : Function.Involutive mate := by
    intro i
    cases hi : label i with
    | inr t => rw [hfixed i t hi, hfixed i t hi]
    | inl a =>
      obtain ⟨b, hb, hba, _himg⟩ := hseamMate i a hi
      obtain ⟨c, hc', hcb, _himg'⟩ := hseamMate (mate i) b hb
      have hca : c = a := Subtype.ext (by rw [hcb, hba, inv_inv])
      apply hlabelInj
      rw [hc', hca, hi]
  refine ⟨G, hG, ℓ, hc, hseam, hphysical, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, mate, hinvol, hfixed, ?_⟩
  intro i a hi
  obtain ⟨b, hb, hba, himg⟩ := hseamMate i a hi
  refine ⟨?_, b, hb, hba, himg⟩
  intro he
  have hab : a = b := Sum.inl.inj (hi.symm.trans (he ▸ hb))
  have hself : a.val = a.val⁻¹ := by rw [← hab] at hba; exact hba
  exact hG ((actual_self_inverse_eq_one Γ a.val hself) ▸ a.property)

end WP.Geometry.HyperbolicModel.FiniteCut
