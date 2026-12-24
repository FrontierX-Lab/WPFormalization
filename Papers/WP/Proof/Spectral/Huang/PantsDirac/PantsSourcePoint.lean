import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsCoordinateSingleton

/-! A canonical actual source point, with every labelled external length retained. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Spectral.PantsDiracProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {hs : WP.Stable 0 3} {S : ClassicalWPTypeSource B0 0 3 hs}

/-- The image of the literal empty FN vectors. No arbitrary point or admitted
existence theorem is chosen. -/
def pantsPoint (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) : G.Moduli 0 3 L :=
  D.toOriginal L hL (BorderedWP.forgetMarking S.referencePeripheral L
    ((D.family.coordinates L hL).chart.symm pantsCoordinate))

lemma eq_pantsPoint (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) (X : G.Moduli 0 3 L) :
    X=pantsPoint D L hL := by
  let _ := pants_original_subsingleton D L hL
  exact Subsingleton.elim _ _

end WP.V5.Spectral.PantsDiracProof
