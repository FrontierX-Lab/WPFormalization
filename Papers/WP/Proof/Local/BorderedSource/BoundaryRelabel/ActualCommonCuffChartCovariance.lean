import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffMarkedDirection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwistCoordinates

/-! A common physical cuff has the same length and real twist action in
the actual marked charts under the same based oriented marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_inv)

/-- The primitive sign and side exchange in the two original cuts
cancel in the real physical twist, including for a nonseparating cuff. -/
theorem original_bordered_common_actual_cuff_chart_covariance
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hWall : r.lift '' axisWall (E.axis j) = axisWall (D.axis i))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hDeck : r.deck (E.axis j).deck = (D.axis i).deck^s) :
    let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    (∀ p : PositiveFNDomain g n, (H p).val.1 j = p.val.1 i) ∧
    (∀ (p : PositiveFNDomain g n) (t : ℝ),
      H (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate j (H p) t) := by
  classical
  let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  have hBoth := original_oriented_marking_cuff_side_sign R.val (E.axis j) (D.axis i)
    (E.sides j) (D.sides i) (D.simple i) r.lift r.deck r.lift_isotopy
    r.lift_equivariant hWall s hs hDeck
  let flip := decide (s = -1)
  have hLeft : r.lift '' componentRegion (E.axis j) (E.sides j).left =
      componentRegion (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) := by
    rcases hs with h | h <;> simpa [flip,h] using hBoth.1
  have hRight : r.lift '' componentRegion (E.axis j) (E.sides j).right =
      componentRegion (D.axis i) (if flip then (D.sides i).left else (D.sides i).right) := by
    rcases hs with h | h <;> simpa [flip,h] using hBoth.2
  have hL := actual_cuff_region_stabilizer_transport R.val (E.axis j) (D.axis i)
    _ _ r.lift r.deck r.lift_equivariant hLeft
  have hR := actual_cuff_region_stabilizer_transport R.val (E.axis j) (D.axis i)
    _ _ r.lift r.deck r.lift_equivariant hRight
  have hLm (v : Deck R.val) (hv : v ∈ componentStabilizer (E.axis j) (E.sides j).left) :
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) :=
    hL ▸ ⟨v,hv,rfl⟩
  have hRm (v : Deck R.val) (hv : v ∈ componentStabilizer (E.axis j) (E.sides j).right) :
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right) :=
    hR ▸ ⟨v,hv,rfl⟩
  have hSameSep := physical_cuff_marked_separating_iff (D.sides i) (E.sides j)
    r.lift r.deck r.lift_equivariant flip hLeft hRight
  have hBase (p : PositiveFNDomain g n) : ∃ rho : BorderedWP.MarkedRepresentation P L,
      C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    obtain ⟨rho,hrho⟩ := Quot.exists_rep (C₀.chart.symm p)
    refine ⟨rho,?_⟩
    change BorderedWP.toMarkedClass rho = _ at hrho
    rw [hrho,C₀.chart.apply_symm_apply]
  change (∀ p : PositiveFNDomain g n, (H p).val.1 j = p.val.1 i) ∧ _
  constructor
  · intro p
    obtain ⟨rho,rfl⟩ := hBase p
    change (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass rho))))).val.1 j = _
    rw [C₀.chart.symm_apply_apply]
    change (C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))).val.1 j = _
    rw [C₁.actualLength,C₀.actualLength]
    change physicalLength (rho.val.hom (r.deck (E.axis j).deck)) = _
    rcases hs with h | h
    · rw [hDeck,h,zpow_one]
    · rw [hDeck,h,zpow_neg_one,map_inv,physicalLength_inv]
  · intro p t
    have hTime : (if flip then -((s : ℝ)*t) else (s : ℝ)*t) = t := by
      rcases hs with h | h <;> norm_num [flip,h]
    obtain hA | ⟨A,_⟩ := D.presentation i
    · obtain hB | ⟨B,_⟩ := E.presentation j
      · have h := original_bordered_relative_separating_twist_covariance C₀ C₁ r i j
          hA hB s hs hDeck flip hLm hRm p t
        rwa [hTime] at h
      · exact ((hSameSep.mp hA.1) B.stableLetter B.sideImage).elim
    · obtain hB | ⟨B,hB⟩ := E.presentation j
      · exact ((hSameSep.mpr hB.1) A.stableLetter A.sideImage).elim
      · have hWord := physical_nonseparating_stable_letter_marked_coset A B
          r.lift r.deck r.lift_equivariant flip hLeft hRight
        have h := original_bordered_relative_nonseparating_twist_covariance C₀ C₁ r i j
          A B hB s hs hDeck flip hLm hWord p t
        rwa [hTime] at h

#print axioms original_bordered_common_actual_cuff_chart_covariance

end WP.V5.BoundaryRelabelProposal
