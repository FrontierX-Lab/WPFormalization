import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure

/-! Same-cuff changes of the relative separating marking preserve the
original Fenchel–Nielsen measure, with all geometric signs included. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_inv)

/-- Based transport of the two original adjacent groups at each shared
separating cuff gives measure preservation in the actual marked charts. -/
theorem original_bordered_relative_separating_cuff_measure
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hD : ∀ i, SeparatingPresentation.{0} (D.sides i))
    (hE : ∀ j, SeparatingPresentation.{0} (E.sides j))
    (s : Fin (pantsDimension g n) → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hAxis : ∀ j, r.deck (E.axis j).deck = (D.axis (e j)).deck ^ (s j))
    (flip : Fin (pantsDimension g n) → Bool)
    (hLeft : ∀ j, ∀ v ∈ componentStabilizer (E.axis j) (E.sides j).left,
      r.deck v ∈ componentStabilizer (D.axis (e j))
        (if flip j then (D.sides (e j)).right else (D.sides (e j)).left))
    (hRight : ∀ j, ∀ v ∈ componentStabilizer (E.axis j) (E.sides j).right,
      r.deck v ∈ componentStabilizer (D.axis (e j))
        (if flip j then (D.sides (e j)).left else (D.sides (e j)).right)) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ _
  let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  let sign (j : Fin (pantsDimension g n)) : ℝ := if flip j then -(s j : ℝ) else (s j : ℝ)
  have hSign (j : Fin (pantsDimension g n)) : sign j = 1 ∨ sign j = -1 := by
    rcases hs j with hj | hj <;> cases hf : flip j <;> simp [sign,hj,hf]
  change MeasurePreserving H (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n)
  apply positiveCoordinateMeasure_preserved_of_signed_common_cuffs H e sign hSign
  · intro p
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
      change BorderedWP.toMarkedClass rho = _ at hrho
      rw [hrho,C₀.chart.apply_symm_apply]
    funext j
    change (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))).val.1 j = p.val.1 (e j)
    rw [←hP,C₀.chart.symm_apply_apply]
    change (C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))).val.1 j =
      (C₀.chart (BorderedWP.toMarkedClass rho)).val.1 (e j)
    rw [C₁.actualLength,C₀.actualLength]
    change physicalLength (rho.val.hom (r.deck (E.axis j).deck)) = _
    rw [hAxis]
    rcases hs j with hj | hj
    · rw [hj,zpow_one]
    · rw [hj,zpow_neg_one,map_inv,physicalLength_inv]
  · intro p i t
    revert p t
    obtain ⟨j,rfl⟩ := e.surjective i
    intro p t
    rw [e.symm_apply_apply]
    have h := original_bordered_relative_separating_twist_covariance C₀ C₁ r
      (e j) j (hD (e j)) (hE j) (s j) (hs j) (hAxis j) (flip j)
      (hLeft j) (hRight j) p t
    change H (borderedFNTwistCoordinate (e j) p t) =
      borderedFNTwistCoordinate j (H p) _ at h
    simpa only [sign,ite_mul,neg_mul] using h

/-- A one-cuff chart needs just the based comparison of its single
physical separating cuff, including the possible exchange of shores. -/
theorem original_bordered_relative_single_separating_cuff_measure
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i : Fin (pantsDimension g n))
    (hOne : Subsingleton (Fin (pantsDimension g n)))
    (hD : SeparatingPresentation.{0} (D.sides i))
    (hE : SeparatingPresentation.{0} (E.sides i))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hAxis : r.deck (E.axis i).deck = (D.axis i).deck^s)
    (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer (E.axis i) (E.sides i).left,
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer (E.axis i) (E.sides i).right,
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right)) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  let := hOne
  refine original_bordered_relative_separating_cuff_measure C₀ C₁ r (Equiv.refl _)
    (fun j => show SeparatingPresentation (D.sides j) from (Subsingleton.elim i j) ▸ hD)
    (fun j => show SeparatingPresentation (E.sides j) from (Subsingleton.elim i j) ▸ hE)
    (fun _ => s) (fun _ => hs) ?_ (fun _ => flip) ?_ ?_
  · intro j
    obtain rfl : j = i := Subsingleton.elim _ _
    exact hAxis
  · intro j
    obtain rfl : j = i := Subsingleton.elim _ _
    exact hLeft
  · intro j
    obtain rfl : j = i := Subsingleton.elim _ _
    exact hRight

#print axioms original_bordered_relative_separating_cuff_measure
#print axioms original_bordered_relative_single_separating_cuff_measure

end WP.V5.BoundaryRelabelProposal
