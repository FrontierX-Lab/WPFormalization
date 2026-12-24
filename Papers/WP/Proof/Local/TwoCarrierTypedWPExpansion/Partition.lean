import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Source
import Papers.WP.Proof.Local.TwoCarrierTypedChild.WindowSource
import Papers.WP.Proof.Local.OuterSignedCarrierWP.CataloguePartition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairTypeEvent
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n r : ℕ} (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable : WP.Stable g n)

/-- Actual typed Window terms are partitioned once by the original
complete cut descriptor isoclasses, never by a count of isomorphisms. -/
theorem actual_typed_window_catalogue_partition (M k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)
    (X:G.Moduli g n (fun _=>0)):
    (∑'sigma:Window (A.model g n X) r W,
      PairTypedChild.typedWindowPairSum (A.model g n X) (hcA g n X)
        (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface)
        (beta X) M k1 k2 tg ta R S j k f q ⟨r,sigma⟩)=
    ∑o:T.Orbit g n r,classifiedTypedWindowPairSum (SB:=SB) A hcA (T.cut o)
      W beta hstable M k1 k2 tg ta R S j k f q X:=by
  exact WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X (beta X)
    (fun sigma=>PairTypedChild.typedWindowPairSum (A.model g n X) (hcA g n X)
      (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface)
      (beta X) M k1 k2 tg ta R S j k f q ⟨r,sigma⟩)

end WP.V5.Stage1.PairTypedWP
