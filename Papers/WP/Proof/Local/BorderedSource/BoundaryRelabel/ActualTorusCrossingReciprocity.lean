import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCrossingStableLetter
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TorusAxialReciprocity
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! The two actual once-crossing periods determine the two signed HNN
letters for the elementary torus length–twist reciprocity. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree

/-- The two actual once-crossing periods fix the geometric stable letters
and yield opposite physical twist-length derivatives, independently of the
letters originally used to construct the twist families. -/
theorem actual_torus_twist_length_reciprocity_of_crossing_periods
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} {D : CutSides a} {E : CutSides b}
    (S₀ : NonseparatingSides D) (T₀ : NonseparatingSides E)
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2, ℝ)) (hP : NormalizesImageAxis rho a.deck P)
    (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ F : SL(2, ℝ), NonseparatingTwistRelation S₀ rho (tauA t) F t)
    (hTwB : ∀ t : ℝ, ∃ F : SL(2, ℝ), NonseparatingTwistRelation T₀ rho (tauB t) F t)
    (sA tA sB tB : ℝ)
    (hTimeA : tA ≤ sA + b.period) (hTimeB : tB ≤ sB + a.period)
    (hStartA : b.axis sA ∈ FN.componentRegion a D.left)
    (hAfterA : b.axis tA ∈ FN.componentRegion a D.right)
    (hTailA : ∀ r ∈ Icc tA (sA + b.period), b.axis r ∈ FN.cutComplement a)
    (hStartB : a.axis (-sB) ∈ FN.componentRegion b E.left)
    (hAfterB : a.axis (-tB) ∈ FN.componentRegion b E.right)
    (hTailB : ∀ r ∈ Icc tB (sB + a.period), a.axis (-r) ∈ FN.cutComplement b) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) (-k) 0 := by
  obtain ⟨S, hS⟩ := actual_single_crossing_axis_selects_stable_letter D b sA tA
    hTimeA hStartA hAfterA hTailA
  let ar := signedTranslatedPSLAxis a 1 true
  have ha (r : ℝ) : ar.axis r = a.axis (-r) := by
    change (1 : PSL2) • a.axis (-r) = _
    rw [one_smul]
  obtain ⟨T, hT⟩ := actual_single_crossing_axis_selects_stable_letter E ar sB tB
    hTimeB (by rwa [ha]) (by rwa [ha]) (fun r hr => by rw [ha]; exact hTailB r hr)
  have hB : T.stableLetter = a.deck⁻¹ := by
    rw [hT]
    change (1 : Deck R.val) * a.deck⁻¹ * 1⁻¹ = a.deck⁻¹
    simp
  have hTwA' (t : ℝ) : ∃ F : SL(2, ℝ), NonseparatingTwistRelation S rho (tauA t) F t := by
    obtain ⟨F, hF⟩ := hTwA t
    exact ⟨F, nonseparatingTwistRelation_change_stableLetter S₀ S rho (tauA t) F t hF⟩
  have hTwB' (t : ℝ) : ∃ F : SL(2, ℝ), NonseparatingTwistRelation T rho (tauB t) F t := by
    obtain ⟨F, hF⟩ := hTwB t
    exact ⟨F, nonseparatingTwistRelation_change_stableLetter T₀ T rho (tauB t) F t hF⟩
  exact actual_torus_nonseparating_twist_length_reciprocity S T rho tauA tauB P Q hP hQ
    hTwA' hTwB' hS hB

end WP.V5.BoundaryRelabelProposal
