import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalChamberReferenceAxis

/-! Pull all inherited interior fine axes back through the same actual
fixed original chamber marking, retaining their whole ordered simple cut. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- The original bordered chamber and its fixed stock reference have
the same ordered actual internal cut classes under the given marking.
The pulled-back reference axes are simultaneously simple and disjoint. -/
theorem original_chamber_core_marking_pulls_back_simple_cut
    {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k r : ℕ}
    {P : PeripheralSystem R.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking R Γ P Q B)
    (b : Fin r → PSLAxis Γ) (hB : IsSimpleCut Γ b)
    (hInternal : ∀ i j, ¬ pslConjugateOrInverse (B.axis j).deck (b i).deck) :
    ∃ c : Fin r → PSLAxis R.val, IsSimpleCut R.val c ∧
      ∀ i, (c i).deck = M.equivalence.symm (b i).deck := by
  have hF (d : Deck Γ) (x : ℍ) :
      M.plane.symm ((d : PSL2) • x) = (M.equivalence.symm d : PSL2) • M.plane.symm x := by
    apply M.plane.injective
    rw [M.plane.apply_symm_apply,M.equivariant,M.equivalence.apply_symm_apply,M.plane.apply_symm_apply]
  have hAx (i : Fin r) : IsAxial (M.equivalence.symm (b i).deck : PSL2) := by
    obtain ⟨a,ha,_⟩ := original_chamber_core_marking_pulls_back_simple_waist M (b i) (hB.1 i) (hInternal i)
    rw [←ha]
    exact ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  obtain ⟨a,hDeck,hSimple⟩ := exists_geometrically_transported_simple_axes Γ R.val b hB
    M.equivalence.symm M.plane.symm hF hAx
  exact ⟨a,hSimple,hDeck⟩

end WP.V5.BoundaryRelabelProposal
