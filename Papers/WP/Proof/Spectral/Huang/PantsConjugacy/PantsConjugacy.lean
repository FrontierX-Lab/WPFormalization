import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsCoordinateSingleton
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualMarkedPantsRigidity

/-! Complete marked pants uniqueness gives an ACTUAL single conjugator,
not merely equality of chosen moduli labels. No F_s witness is postulated. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.PantsConjugacyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {hs : WP.Stable 0 3} {S : ClassicalWPTypeSource B0 0 3 hs}

/-- For all actual external lengths/labels, equality of the unique marked
pants class is upgraded to one literal PSL conjugator for EVERY deck word. -/
theorem pants_representations_conjugate (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i)
    (rho sigma : BorderedWP.MarkedRepresentation S.referencePeripheral L) :
    ∃ c : PSL2, ∀ a, sigma.val.hom a=c⁻¹*rho.val.hom a*c := by
  clear D hL
  exact BorderedWP.TraceCoordinates.actual_original_pants_representations_conjugate
    S.reference S.referencePeripheral S.pants L rho sigma

end WP.V5.Spectral.PantsConjugacyProof
