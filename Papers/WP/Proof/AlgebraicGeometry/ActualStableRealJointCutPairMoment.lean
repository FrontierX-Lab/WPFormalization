import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairRaw

/-! Pair thresholds can be tested in every, or any, representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n} {L : Fin n → ℝ}

def pairMoment (i j : Fin n) (x : BorderedWP.Moduli P L) : ℝ :=
  Quot.lift (fun ρ => sInf (pairValues i j ρ))
    (fun _ _ h => congrArg sInf (pairValues_orbit i j h)) x

theorem pairMoment_bounds (i j : Fin n) (x : BorderedWP.Moduli P L) :
    0 ≤ pairMoment i j x ∧ pairMoment i j x ≤ 1 := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  have h : 1 ∈ pairValues i j ρ := Or.inl rfl
  have h' : 0 ∈ lowerBounds (pairValues i j ρ) := fun {s} hs => pairValues_nonneg i j ρ s hs
  exact ⟨le_csInf ⟨1, h⟩ h', csInf_le ⟨0, h'⟩ h⟩

theorem pairMoment_iff (i j : Fin n) (ρ : BorderedWP.MarkedRepresentation P L)
    {c : ℝ} (hc : c ≤ 1) :
    c ≤ pairMoment i j (BorderedWP.toModuli ρ) ↔
      ∀ a b : Deck G.val, pslConjugateOrInverse (P.generator i) a →
        pslConjugateOrInverse (P.generator j) b →
        physicalLength (ρ.val.hom (b * a)) = 0 ∨
          c ≤ physicalLength (ρ.val.hom (b * a)) ^ 2 / 2 := by
  change c ≤ sInf (pairValues i j ρ) ↔ _
  have h' : 0 ∈ lowerBounds (pairValues i j ρ) := fun {s} hs => pairValues_nonneg i j ρ s hs
  constructor
  · intro h a b ha hb
    refine or_iff_not_imp_left.mpr fun hn => le_trans h (csInf_le ⟨0, h'⟩ ?_)
    exact Or.inr ⟨a, b, ha, hb, hn, rfl⟩
  · refine fun h => le_csInf ⟨1, Or.inl rfl⟩ ?_
    rintro s (rfl | ⟨a, b, ha, hb, hn, rfl⟩)
    · exact hc
    · exact (h a b ha hb).resolve_left hn

theorem pairMoment_lt (i j : Fin n) (ρ : BorderedWP.MarkedRepresentation P L)
    {c : ℝ} (hc : c ≤ 1) :
    pairMoment i j (BorderedWP.toModuli ρ) < c ↔
      ∃ a b : Deck G.val, pslConjugateOrInverse (P.generator i) a ∧
        pslConjugateOrInverse (P.generator j) b ∧
        physicalLength (ρ.val.hom (b * a)) ≠ 0 ∧
          physicalLength (ρ.val.hom (b * a)) ^ 2 / 2 < c := by
  rw [← not_le, pairMoment_iff i j ρ hc]
  push Not
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
