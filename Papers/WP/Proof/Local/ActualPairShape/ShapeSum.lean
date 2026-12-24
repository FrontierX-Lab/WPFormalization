import Papers.WP.Proof.Local.ActualPairShape.Pointwise

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairShape
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hstable : WP.Stable g n)
  (F : ∀p : ActualPoint A hcA beta D W,
    PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)

local instance shapeLiftDiscrete (X : G.Moduli g n (fun _=>0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=
  source_lift_discrete (A.model g n X).surface _
local instance shapeLiftFree (X : G.Moduli g n (fun _=>0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=
  source_lift_free (A.model g n X).surface _
open scoped BigOperators


/-- Literal original actual curve Windows of one complete descriptor
isoclass, weighted by their actual TWO native component fibre sum. An
isomorphism is only tested for existence, never counted with multiplicity. -/
def classifiedWindowPairSum (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞:=
  ∑'sigma : Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism D) then
      GlobalPairWindows.windowPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
        (chosenSourceLift (A.model g n X).surface) (beta X) M R S j k f q ⟨r,sigma⟩ else 0

/-- The normally identified family's invariant shape sum is exactly the
original actual Window sum, for both kernels and ONE complete root isomorphism. -/
theorem true_shape_pair_eq_original_window_class
    (hF : PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) (X : G.Moduli g n (fun _=>0)) :
    trueShapeSum A hcA beta D W W0 S0 st F
      (OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq) X=
    classifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q X:=by
  unfold trueShapeSum classifiedWindowPairSum
  apply tsum_congr
  intro sigma
  split_ifs with hSigma
  · exact pairObservable_eq_actual_window_pair_sum A hcA W0 S0 D W beta st hstable F
      ⟨X,sigma,hSigma⟩ hF M R S j k f hf q hq
  · rfl

end WP.V5.Stage1.PairShape
