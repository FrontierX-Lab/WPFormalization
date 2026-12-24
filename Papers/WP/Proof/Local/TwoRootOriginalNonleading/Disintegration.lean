import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Window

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


/-- The selected stratum of all actual windows in this descriptor class. -/
def classifiedWindowPairStratumSum (leading : Bool) (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞:=
  ∑'sigma : Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism D) then
      windowPairStratumSum (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
        (chosenSourceLift (A.model g n X).surface) (beta X) leading M R S j k f q ⟨r,sigma⟩ else 0

/-- The normally identified family's invariant shape sum is exactly the
original actual Window sum, for both kernels and ONE complete root isomorphism. -/
theorem true_shape_pair_stratum_eq_original_window_class
    (hF : PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (leading : Bool) (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) (X : G.Moduli g n (fun _=>0)) :
    trueShapeSum A hcA beta D W W0 S0 st F
      (OrderedPairCut.pairStratumObservable W0 S0 D st leading M R S j k f hf q hq) X=
    classifiedWindowPairStratumSum (SB:=SB) A hcA D W beta hstable leading M R S j k f q X:=by
  unfold trueShapeSum classifiedWindowPairStratumSum
  apply tsum_congr
  intro sigma
  split_ifs with hSigma
  · exact pairStratumObservable_eq_actual_window_pair_sum A hcA W0 S0 D W beta st hstable F
      ⟨X,sigma,hSigma⟩ hF leading M R S j k f hf q hq
  · rfl

/-- Exact original WP disintegration on a cut stratum for one genuine
descriptor, with its original orientation and twist factors. -/
theorem actual_descriptor_pair_stratum_window_disintegration
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∀ (leading : Bool) (M : ℕ) (R S : ℝ) (j k : ℕ)
      (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
      (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q),
      Measurable (classifiedWindowPairStratumSum (SB:=SB) A hcA D W beta hstable leading M R S j k f q) ∧
      Measurable (fun x : PositiveLengths r=>∫⁻Y : PieceTuple (G:=G) D x.val,
        OrderedPairCut.pairStratumObservable W0 S0 D st leading M R S j k f hf q hq ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻X,classifiedWindowPairStratumSum (SB:=SB) A hcA D W beta hstable leading M R S j k f q X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              OrderedPairCut.pairStratumObservable W0 S0 D st leading M R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) D x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S0 D W beta st hstable hLabels h11 h20 hConnected hEuler
  intro leading M R S j k f hf q hq
  have he : trueShapeSum A hcA beta D W W0 S0 st F
      (OrderedPairCut.pairStratumObservable W0 S0 D st leading M R S j k f hf q hq)=
      classifiedWindowPairStratumSum (SB:=SB) A hcA D W beta hstable leading M R S j k f q:=by
    funext X
    exact true_shape_pair_stratum_eq_original_window_class A hcA W0 S0 D W beta st hstable F
      hF leading M R S j k f hf q hq X
  have hh := hLaw _
    (OrderedPairCut.measurable_pairStratumObservable W0 S0 D st leading M R S j k f hf q hq)
    (OrderedPairCut.pairStratumObservable_invariant W0 S0 D st leading M R S j k f hf q hq)
  rw [he] at hh
  exact hh

/-- The nonleading pairs of all actual windows in this descriptor class. -/
def nonleadingClassifiedWindowPairSum (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞:=
  ∑'sigma : Window (A.model g n X) r W,
    if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism D) then
      nonleadingWindowPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
        (chosenSourceLift (A.model g n X).surface) (beta X) M R S j k f q ⟨r,sigma⟩ else 0

theorem true_shape_nonleading_pair_eq_original_window_class
    (hF : PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) (X : G.Moduli g n (fun _=>0)) :
    trueShapeSum A hcA beta D W W0 S0 st F
      (OrderedPairCut.nonleadingPairObservable W0 S0 D st M R S j k f hf q hq) X=
    nonleadingClassifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q X:=
  true_shape_pair_stratum_eq_original_window_class A hcA W0 S0 D W beta st hstable F
    hF false M R S j k f hf q hq X

theorem actual_descriptor_nonleading_pair_window_disintegration
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑c,D.genus c)+r+1=g+D.components) :
    ∀(M : ℕ) (R S : ℝ) (j k : ℕ)
      (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
      (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q),
      Measurable (nonleadingClassifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q) ∧
      Measurable (fun x : PositiveLengths r=>∫⁻Y : PieceTuple (G:=G) D x.val,
        OrderedPairCut.nonleadingPairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
          ∂pieceWP (G:=G) D x.val) ∧
      (∫⁻X,nonleadingClassifiedWindowPairSum (SB:=SB) A hcA D W beta hstable M R S j k f q X
          ∂G.wpMeasure g n (fun _=>0))=
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤W},
            (∫⁻Y : PieceTuple (G:=G) D x.val,
              OrderedPairCut.nonleadingPairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) D x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=
  actual_descriptor_pair_stratum_window_disintegration A hcA W0 S0 D W beta st hstable
    hLabels h11 h20 hConnected hEuler false

end WP.V5.Stage1.PairShape
