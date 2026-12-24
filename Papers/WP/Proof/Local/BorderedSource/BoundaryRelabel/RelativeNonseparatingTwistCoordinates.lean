import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedCuffStableLetters

/-! The actual signed nonseparating twist is covariant in the original
bordered coordinate charts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (quarterTurn_frameTranslation)
open WP.V5.RootedHolonomy.PositiveFrame (project)

/-- The exact FN coordinate change intertwines the two literal physical
nonseparating twist flows after normalizing their relative based marking. -/
theorem original_bordered_relative_nonseparating_twist_covariance
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (A : NonseparatingSides (D.sides i)) (B : NonseparatingSides (E.sides j))
    (hB : NonseparatingPresentation.{0} B)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hAxis : r.deck (E.axis j).deck = (D.axis i).deck^s)
    (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer (E.axis j) (E.sides j).left,
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hWord : (if flip then A.stableLetter else A.stableLetter⁻¹) * r.deck B.stableLetter ∈
      componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (p : PositiveFNDomain g n) (t : ℝ) :
    let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    H (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate j (H p) (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  let t' := if flip then -((s : ℝ)*t) else (s : ℝ)*t
  obtain ⟨rho,hRho⟩ := Quot.exists_rep (C₀.chart.symm p)
  have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    change BorderedWP.toMarkedClass rho = _ at hRho
    rw [hRho,C₀.chart.apply_symm_apply]
  obtain ⟨tau,hTau,_⟩ := C₀.physicalTwists rho i t
  have hOld : C₀.chart (BorderedWP.toMarkedClass tau) = borderedFNTwistCoordinate i p t := by
    apply Subtype.ext
    rw [C₀.actualTwist rho tau _ _ hTau,hP]
    rfl
  obtain ⟨P₀,hBad | ⟨A₀,_,hTauA⟩⟩ := hTau
  · exact (hBad.1.1 A.stableLetter A.sideImage).elim
  have hTw := nonseparating_twist_change_stable_letter A₀ A
    (physical_nonseparating_stable_letters_same_coset A₀ A) rho.val tau.val P₀ t hTauA
  obtain ⟨P₁,d,hMoved⟩ := relative_nonseparating_physical_twist_transport A B
    r.deck.toMonoidHom s hs hAxis flip hLeft hWord rho.val tau.val P₀ t hTw
  obtain ⟨eta,hEta,_⟩ := C₁.physicalTwists (r.move P L rho) j t'
  have hNew : C₁.chart (BorderedWP.toMarkedClass eta) =
      borderedFNTwistCoordinate j (C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))) t' :=
    Subtype.ext (C₁.actualTwist _ _ _ _ hEta)
  obtain ⟨Q,hBad | ⟨B₀,_,hEtaQ⟩⟩ := hEta
  · exact (hBad.1.1 B.stableLetter B.sideImage).elim
  have hEtaB := nonseparating_twist_change_stable_letter B₀ B
    (physical_nonseparating_stable_letters_same_coset B₀ B) (r.move P L rho).val eta.val Q t' hEtaQ
  have hEqFrame : physicalAxisTranslation Q t' = physicalAxisTranslation P₁ t' :=
    actual_twist_translation_eq_of_normalizations Q P₁ _ hEtaB.1.1
      (hEtaB.1.2.symm.trans hMoved.1.2) t'
  have hComp : eta.val.hom = (MulAut.conj d).toMonoidHom.comp (r.move P L tau).val.hom := by
    apply nonseparating_hom_eq_of_same_component_values B hB _ _
    · rw [hEtaB.2.2,hEqFrame]
      exact hMoved.2.2.symm
    · intro v
      exact (hEtaB.2.1 v).trans (hMoved.2.1 v).symm
  have hRel : BorderedWP.toMarkedClass (r.move P L tau) = BorderedWP.toMarkedClass eta := by
    apply Quot.sound
    refine ⟨d⁻¹,fun b => ?_⟩
    rw [hComp]
    change d*(r.move P L tau).val.hom b*d⁻¹ = (d⁻¹)⁻¹*(r.move P L tau).val.hom b*d⁻¹
    rw [inv_inv]
  change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm (borderedFNTwistCoordinate i p t))) =
    borderedFNTwistCoordinate j (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))) t'
  rw [← hOld,← hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply]
  change C₁.chart (BorderedWP.toMarkedClass (r.move P L tau)) = _
  rw [hRel]
  exact hNew

#print axioms original_bordered_relative_nonseparating_twist_covariance

end WP.V5.BoundaryRelabelProposal
