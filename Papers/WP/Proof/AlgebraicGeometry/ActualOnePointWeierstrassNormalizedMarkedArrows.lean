import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassGlobalMarkedWeights
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassNormalizedArrowEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRescaleFaithfulness

/-! The original marked arrows on the two normalized short cubic charts. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] {A B A' B' : R}

private def markedCubicIsoOfWeight
    (u : {u : Rˣ // (u : R) ^ 4 * A = A' ∧ (u : R) ^ 6 * B = B'}) :
    MarkedCubicIso R A B A' B' :=
  projectiveRescaleMarkedCubicIso u.val u.property.1 u.property.2

/-- All original marked isomorphisms and the weighted units defining them correspond
over the entire affine base, including bases with nilpotent elements. -/
def markedCubicIso_weightedUnitsEquiv (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    MarkedCubicIso R A B A' B' ≃
      {u : Rˣ // (u : R) ^ 4 * A = A' ∧ (u : R) ^ 6 * B = B'} :=
  (Equiv.ofBijective markedCubicIsoOfWeight (by
    constructor
    · intro u v h
      let e := markedCubicIsoOfWeight u
      obtain ⟨w, hA, hB, hX, hY⟩ := markedCubicIso_weight_overRing e h₂ h₃
      obtain ⟨w, _, hUnique⟩ :=
        existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout e w hA hB hX hY
      have hu : RealisesMarkedCubicIso e u.val := ⟨u.property.1, u.property.2, rfl⟩
      have hv : RealisesMarkedCubicIso e v.val := ⟨v.property.1, v.property.2, h.symm⟩
      exact Subtype.ext ((hUnique _ hu).trans (hUnique _ hv).symm)
    · intro e
      obtain ⟨u, hA, hB, hX, hY⟩ := markedCubicIso_weight_overRing e h₂ h₃
      obtain ⟨u, ⟨hA, hB, h⟩, _⟩ :=
        existsUnique_projectiveRescaleMarkedCubicIso_of_affine_readout e u hA hB hX hY
      exact ⟨⟨u, hA, hB⟩, h⟩)).symm

variable (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))

/-- The arrows between actual cubic families with first coefficient one. -/
def normalizedFirstChart_markedIsoEquiv (b b' : R) :
    MarkedCubicIso R 1 b 1 b' ≃ {u : Rˣ // (u : R) ^ 4 = 1 ∧ b' = (u : R) ^ 6 * b} :=
  (markedCubicIso_weightedUnitsEquiv h₂ h₃).trans
    (Equiv.subtypeEquivRight (fun u => normalizedFirstChartArrow_iff u b b'))

/-- The arrows between actual cubic families with second coefficient one. -/
def normalizedSecondChart_markedIsoEquiv (a a' : R) :
    MarkedCubicIso R a 1 a' 1 ≃ {u : Rˣ // (u : R) ^ 6 = 1 ∧ a' = (u : R) ^ 4 * a} :=
  (markedCubicIso_weightedUnitsEquiv h₂ h₃).trans
    (Equiv.subtypeEquivRight (fun u => normalizedSecondChartArrow_iff u a a'))

/-- A mixed arrow between actual normalized cubic families has the displayed unit parameter. -/
def normalizedFirstToSecondChart_markedIsoEquiv (b a' : R) :
    MarkedCubicIso R 1 b a' 1 ≃ {u : Rˣ // b = (↑u⁻¹ : R) ^ 6 ∧ a' = (u : R) ^ 4} :=
  (markedCubicIso_weightedUnitsEquiv h₂ h₃).trans
    (Equiv.subtypeEquivRight (fun u => normalizedFirstToSecondChartArrow_iff u b a'))

/-- The same mixed arrows with source and target reversed. -/
def normalizedSecondToFirstChart_markedIsoEquiv (a b' : R) :
    MarkedCubicIso R a 1 1 b' ≃ {u : Rˣ // a = (↑u⁻¹ : R) ^ 4 ∧ b' = (u : R) ^ 6} :=
  (markedCubicIso_weightedUnitsEquiv h₂ h₃).trans
    (Equiv.subtypeEquivRight (fun u => normalizedSecondToFirstChartArrow_iff u a b'))

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
