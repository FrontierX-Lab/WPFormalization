import Papers.WP.Proof.Local.TwoCarrierPhysicalTypeEvent.Source
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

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
  (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n : ℕ}
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable:WP.Stable g n)

/-- The original ordered physical fibre product at two geometric
carrier types. The type event is independent of all tests and windows. -/
def originalTypedPairSum (k1 k2:ℕ)(tg ta:Fin 2→ℕ)(R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)
    (X:G.Moduli g n (fun _=>0)):ℝ≥0∞:=by
  let B:=A.model g n X
  let SP:=FinitePrimitive.originalSupportingPieces B (hcA g n X) (chosenSourceLift B.surface)
  exact ∑'Y:CarrierImage B (hcA g n X) SP,∑'Z:CarrierImage B (hcA g n X) SP,
    if BarePhysicalPairType B (hcA g n X) (chosenSourceLift B.surface)
      (beta X) k1 k2 tg ta SP SP (Y,Z) then
      PhysicalPairCut.physicalProduct B (hcA g n X) (SB.regularity g n hstable X)
        SP SP R S j k f q (Y,Z) else 0

end WP.V5.Stage1.PairTypedWP
