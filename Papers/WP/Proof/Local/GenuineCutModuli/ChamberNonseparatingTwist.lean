import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberTwistRestriction

/-! A nonseparating interior cuff changes the literal child HNN letter by
its physical axial translation, with the actual relative marking allowed. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

private theorem physicalAxisTranslation_conjugate_frame (B A : SL(2, ℝ)) (t : ℝ) :
    physicalAxisTranslation (B * A) t =
      (QuotientGroup.mk B : PSL2) * physicalAxisTranslation A t * (QuotientGroup.mk B : PSL2)⁻¹ := by
  unfold physicalAxisTranslation
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  congr 1
  group

/-- Restrict one physically normalized interior nonseparating twist to its
actual marked chamber. The left and right basepoint words may differ; their
specified roles preserve the literal orientation in the local HNN relation. -/
theorem original_marked_chamber_restricts_nonseparating_twist
    {R S : CofiniteSurfaceGroup} {n g b h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val b}
    {L : Fin n → ℝ} {M : Fin b → ℝ}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h b))
    (U : NonseparatingSides (D.sides i)) (V : NonseparatingSides (E.sides j))
    (hV : NonseparatingPresentation.{0} V)
    (J : Deck S.val →* Deck R.val)
    (u₀ u₁ : componentStabilizer (D.axis i) (D.sides i).left)
    (hDeck : J (E.axis j).deck = u₀.val * (D.axis i).deck * u₀.val⁻¹)
    (hVertex : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).left,
      J d ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hStable : J V.stableLetter = u₀.val * U.stableLetter * u₁.val)
    (rho tau : BorderedWP.MarkedRepresentation P L)
    (r s : BorderedWP.MarkedRepresentation Q M)
    (hr : r.val = restrictMarkedHolonomy J rho.val) (hs : s.val = restrictMarkedHolonomy J tau.val)
    (A : SL(2, ℝ)) (t : ℝ) (ht : NonseparatingTwistRelation U rho.val tau.val A t) :
    BorderedWP.PhysicalTwistRelation E j r s t := by
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (rho.val.hom u₀.val)
  have hFrame (z : ℝ) : physicalAxisTranslation (B * A) z =
      rho.val.hom u₀.val * physicalAxisTranslation A z * (rho.val.hom u₀.val)⁻¹ := by
    rw [physicalAxisTranslation_conjugate_frame, hB]
  refine ⟨B * A, Or.inr ⟨V, hV, ?_, ?_, ?_⟩⟩
  · rw [hr]
    change NormalizesImageAxis rho.val (J (E.axis j).deck) (B * A)
    rw [hDeck]
    unfold NormalizesImageAxis
    simp only [map_mul, map_inv, physicalLength_conjugate]
    exact ⟨ht.1.1, by rw [hFrame, ← ht.1.2]⟩
  · intro d
    rw [hr, hs]
    exact ht.2.1 ⟨J d.val, hVertex _ d.property⟩
  · rw [hr, hs]
    change tau.val.hom (J V.stableLetter) = physicalAxisTranslation (B * A) t * rho.val.hom (J V.stableLetter)
    simp only [hStable, map_mul, ht.2.1 u₀, ht.2.1 u₁, ht.2.2, hFrame]
    group

end WP.V5.BoundaryRelabelProposal
