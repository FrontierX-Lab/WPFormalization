import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation

/-! The reciprocal physical derivatives for the two opposite HNN words
of the elementary one-holed-torus move. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv)
open WP.V5.RootedHolonomy.PositiveFrame (project)

private theorem physicalAxisTranslation_neg (P : SL(2,ℝ)) (t : ℝ) :
    physicalAxisTranslation P (-t) = (physicalAxisTranslation P t)⁻¹ := by
  change project (P*diagonal (-t)*P⁻¹) = (project (P*diagonal t*P⁻¹))⁻¹
  rw [← map_inv,← diagonal_inv]
  congr 1
  group

/-- If the actual stable letters are identified with the crossing cuff and
the inverse of its partner, the two true nonseparating length derivatives
are opposite at the original mixed structure. -/
theorem actual_torus_nonseparating_twist_length_reciprocity
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} {D : CutSides a} {E : CutSides b}
    (S : NonseparatingSides D) (T : NonseparatingSides E)
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2,ℝ)) (hP : NormalizesImageAxis rho a.deck P)
    (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ F : SL(2,ℝ), NonseparatingTwistRelation S rho (tauA t) F t)
    (hTwB : ∀ t : ℝ, ∃ F : SL(2,ℝ), NonseparatingTwistRelation T rho (tauB t) F t)
    (hAb : S.stableLetter = b.deck) (hBa : T.stableLetter = a.deck⁻¹) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) (-k) 0 := by
  obtain ⟨k,h₁,h₂⟩ := actual_PSL_axial_insert_length_reciprocity P Q _ _ hP.1 hQ.1
  have hWordA (t : ℝ) : (tauA t).hom b.deck =
      physicalAxisTranslation P t * physicalAxisTranslation Q (physicalLength (rho.hom b.deck)) := by
    obtain ⟨F,hF⟩ := hTwA t
    have hS := hF.2.2
    rw [hAb,hQ.2] at hS
    rw [hS,actual_twist_translation_eq_of_normalizations F P _ hP.1
      (hF.1.2.symm.trans hP.2) t]
  have hWordB (t : ℝ) : physicalLength ((tauB t).hom a.deck) =
      physicalLength (physicalAxisTranslation Q (-t) *
        physicalAxisTranslation P (physicalLength (rho.hom a.deck))) := by
    obtain ⟨F,hF⟩ := hTwB t
    have hT := hF.2.2
    rw [hBa,map_inv,map_inv,actual_twist_translation_eq_of_normalizations F Q _ hQ.1
      (hF.1.2.symm.trans hQ.2) t] at hT
    have he := congrArg Inv.inv hT
    rw [inv_inv,mul_inv_rev,inv_inv,hP.2,← physicalAxisTranslation_neg] at he
    rw [he]
    let A := physicalAxisTranslation P (physicalLength (rho.hom a.deck))
    let B := physicalAxisTranslation Q (-t)
    change physicalLength (A*B) = physicalLength (B*A)
    rw [show A*B = A*(B*A)*A⁻¹ by group,physicalLength_conjugate]
  exact ⟨k,(funext fun t => congrArg physicalLength (hWordA t)) ▸ h₁,(funext hWordB) ▸ h₂⟩

#print axioms actual_torus_nonseparating_twist_length_reciprocity

end WP.V5.BoundaryRelabelProposal
