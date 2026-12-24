import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Objects
import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Partition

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
open WP.V5.Stage1.PairTypeEvent WP.V5.Stage1.PairTypedChild
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n : ℕ}
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable : WP.Stable g n)


/-- Exact once-only actual typed descriptor expansion of the original
physical pair contribution, with source budgets supplied by nonzero activity. -/
theorem original_typed_classified_finite_expansion (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)(X:G.Moduli g n (fun _=>0)):
    originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k f q X=
    ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),
      (r.factorial:ℝ≥0∞)⁻¹*∑o:T.Orbit g n r,
        classifiedTypedWindowPairSum (SB:=SB) A hcA (T.cut o)
          (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
          (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f q X:=by
  let SP:=FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface)
  have he:=original_fixed_types_physical_window_expansion (A.model g n X) (hcA g n X)
    (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface) (beta X)
    k1 k2 tg ta SP SP R S hR hS j k f hf q hq
  change originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k f q X=_ at he
  exact he.trans (Finset.sum_congr rfl (fun r _hr=>congrArg
    (fun z:ℝ≥0∞=>(r.factorial:ℝ≥0∞)⁻¹*z)
    (actual_typed_window_catalogue_partition (SB:=SB) A T hcA
      (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
      (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f q X)))

end WP.V5.Stage1.PairTypedWP
