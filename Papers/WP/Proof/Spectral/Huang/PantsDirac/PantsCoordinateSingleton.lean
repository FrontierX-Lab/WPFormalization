import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! The actual fixed-labelled-(0,3) marked and unmarked source has no internal
FN coordinate. Singleton statements are DERIVED, not source fields. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.Spectral.PantsDiracProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking

/-- Literal empty internal length/twist vectors; external boundary lengths
are NOT set to zero here and remain all three original labelled parameters. -/
def pantsCoordinate : PositiveFNDomain 0 3 :=
  ⟨(fun _=>0,fun _=>0),by
    intro i
    have hi:=i.isLt
    unfold pantsDimension at hi
    omega⟩

instance pantsCoordinate_subsingleton : Subsingleton (PositiveFNDomain 0 3) := by
  constructor
  intro x y
  apply Subtype.ext
  apply Prod.ext
  · funext i
    have hi:=i.isLt
    unfold pantsDimension at hi
    omega
  · funext i
    have hi:=i.isLt
    unfold pantsDimension at hi
    omega

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {hs : WP.Stable 0 3} {S : ClassicalWPTypeSource B0 0 3 hs}

lemma pants_marked_subsingleton (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) :
    Subsingleton (BorderedWP.MarkedClass S.referencePeripheral L) := by
  constructor
  intro x y
  apply (D.family.coordinates L hL).chart.injective
  exact Subsingleton.elim _ _

lemma pants_moduli_subsingleton (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) :
    Subsingleton (BorderedWP.Moduli S.referencePeripheral L) := by
  let _ := pants_marked_subsingleton D L hL
  constructor
  intro x y
  induction x using Quot.inductionOn with
  | h rho =>
    induction y using Quot.inductionOn with
    | h sigma =>
      exact congrArg (BorderedWP.forgetMarking S.referencePeripheral L)
        (Subsingleton.elim (BorderedWP.toMarkedClass rho) (BorderedWP.toMarkedClass sigma))

lemma pants_original_subsingleton (D : ClassicalBorderedTypeSource S)
    (L : Fin 3→ℝ) (hL : ∀ i, 0 ≤ L i) : Subsingleton (G.Moduli 0 3 L) := by
  let _ := pants_moduli_subsingleton D L hL
  constructor
  intro x y
  exact (D.toOriginal L hL).symm.injective (Subsingleton.elim _ _)

end WP.V5.Spectral.PantsDiracProof
