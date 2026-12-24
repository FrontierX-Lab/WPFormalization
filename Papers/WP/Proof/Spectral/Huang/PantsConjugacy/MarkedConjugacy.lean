import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! Generic actual holonomy conjugacy is an equivalence. Thus equality in
the literal Quot quotient yields a genuine single PSL conjugator. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PantsConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP

lemma representationConjugate_equivalence (R : CofiniteSurfaceGroup) :
    Equivalence (RepresentationConjugate (R:=R)) := by
  constructor
  · intro rho
    exact ⟨1,by intro b; group⟩
  · rintro rho sigma ⟨h,hh⟩
    refine ⟨h⁻¹,?_⟩
    intro b
    rw [hh b]
    group
  · rintro rho sigma tau ⟨h,hh⟩ ⟨k,hk⟩
    refine ⟨h*k,?_⟩
    intro b
    rw [hk b,hh b]
    group

lemma markedConjugate_equivalence {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n→ℝ) :
    Equivalence (fun rho sigma : BorderedWP.MarkedRepresentation P L=>
      RepresentationConjugate rho.val sigma.val) :=
  (representationConjugate_equivalence R).comap Subtype.val

lemma conjugate_of_marked_class_eq {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n→ℝ}
    (rho sigma : BorderedWP.MarkedRepresentation P L)
    (he : BorderedWP.toMarkedClass rho=BorderedWP.toMarkedClass sigma) :
    ∃ c : PSL2, ∀ a, sigma.val.hom a=c⁻¹*rho.val.hom a*c := by
  exact (markedConjugate_equivalence P L).eqvGen_iff.mp (Quot.eqvGen_exact he)

end WP.V5.Spectral.PantsConjugacyProof
