import Papers.WP.Proof.Local.TwoCarrierIncidentCutoff.PairZero
import Papers.WP.Proof.Local.ActualPairShape.Pointwise

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.ActualPairUnbox
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hstable : WP.Stable g n)
  (F : ∀p : ActualPoint A hcA beta D W,
    PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
  (p : ActualPoint A hcA beta D W)
local instance pairUnboxLiftDiscrete : DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group:=
  source_lift_discrete (A.model g n p.1).surface _
local instance pairUnboxLiftFree : IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ:=
  source_lift_free (A.model g n p.1).surface _



open scoped BigOperators
open WP.V5.Stage1 WP.V5.ActualPairCutoff
include hstable in
/-- The ORIGINAL identified two-root observable vanishes on an actual
bad physical edge. Both child images come from the SAME true cut. -/
theorem identified_pair_observable_zero
    (hF:PointwiseReindexedFamily A hcA beta D W W0 Slices st F)
    (M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (hBad:∃e:Fin r,DisjointSourceWindow.pairCurveWindow R S j k<
      (actualLengths A hcA beta D W p).val e):
    OrderedPairCut.pairObservable W0 Slices D st M R S j k f hf q hq
      (decode A hcA beta D W W0 Slices st F p)=0:=by
  rw [PairShape.pairObservable_eq_actual_window_pair_sum A hcA W0 Slices D W beta st hstable F p
    hF M R S j k f hf q hq]
  unfold GlobalPairWindows.windowPairSum
  apply ENNReal.tsum_eq_zero.mpr
  intro roots
  apply actual_covered_pair_NN_product_zero (A.model g n p.1) (hcA g n p.1)
    (SB.regularity g n hstable p.1) (chosenSourceLift (A.model g n p.1).surface)
    (nativeTuple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (beta p.1) (roots.val 0) (roots.val 1) ?_ R S hR hS j k ?_ f hf q hq
  · intro e
    obtain ⟨b,i,hi⟩:=roots.property.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · obtain ⟨e,he⟩:=hBad
    refine ⟨e,?_⟩
    simpa only [DisjointSourceWindow.pairCurveWindow,actualLengths,
      WP.V5.Stage1.OriginalMarkedCut.sourceCurve,nativeTuple,Equiv.symm_apply_apply] using he

end WP.V5.ActualPairUnbox
