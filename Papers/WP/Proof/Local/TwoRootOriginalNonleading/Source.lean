import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Disintegration
import Papers.WP.Proof.Local.GlobalDisjointPairWP.Spatial
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.GlobalPairWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n : ℕ}
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable : WP.Stable g n)



variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)


/-- The original rank-normalized physical Window expansion on either cut
stratum, with the same physical window and root budget as the full sum. -/
def originalPairStratumWindowSum (leading : Bool) (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (2 * (DisjointSourceWindow.pairRootCap R S j k + 2) + 1),
    (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' sigma : Window (A.model g n X) r (DisjointSourceWindow.pairCurveWindow R S j k),
        PairShape.windowPairStratumSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface) (beta X)
          leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩

/-- Disintegrate the selected stratum of the original two-carrier Window sum
with the original orbit, slot and edge factors. -/
theorem original_pair_stratum_window_wp_formula
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (leading : Bool) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalPairStratumWindowSum (SB:=SB) A hcA beta hstable leading R S j k f q) ∧
    (∫⁻X,originalPairStratumWindowSum (SB:=SB) A hcA beta hstable leading R S j k f q X
        ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤DisjointSourceWindow.pairCurveWindow R S j k},
            (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
              OrderedPairCut.pairStratumObservable W0 S0 (T.cut o) (T.cut_stable o)
                leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  have hLaw (r : ℕ) (o : T.Orbit g n r):=
    PairShape.actual_descriptor_pair_stratum_window_disintegration A hcA W0 S0 (T.cut o)
      (DisjointSourceWindow.pairCurveWindow R S j k) beta (T.cut_stable o) hstable
      hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
      leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f hf q hq
  have hMeas (r : ℕ) (o : T.Orbit g n r) := (hLaw r o).1
  have hSumMeas (r : ℕ) : Measurable (fun X : G.Moduli g n (fun _=>0)=>
      ∑o : T.Orbit g n r,PairShape.classifiedWindowPairStratumSum (SB:=SB) A hcA (T.cut o)
        (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
        leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f q X):=by
    exact Finset.measurable_sum _ (fun o _ho=>hMeas r o)
  have he : originalPairStratumWindowSum (SB:=SB) A hcA beta hstable leading R S j k f q=
      fun X=>∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),
        (r.factorial : ℝ≥0∞)⁻¹*
          ∑o : T.Orbit g n r,PairShape.classifiedWindowPairStratumSum (SB:=SB) A hcA (T.cut o)
            (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
            leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f q X:=by
    funext X
    unfold originalPairStratumWindowSum
    apply Finset.sum_congr rfl
    intro r _hr
    apply congrArg (fun v : ℝ≥0∞ => (r.factorial : ℝ≥0∞)⁻¹ * v)
    exact WP.V5.OuterSigned.actual_window_catalogue_partition A T hcA X (beta X)
      (fun sigma => PairShape.windowPairStratumSum (A.model g n X) (hcA g n X)
        (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface) (beta X)
        leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩)
  have hOuterMeas (r : ℕ) : Measurable (fun X : G.Moduli g n (fun _=>0)=>
      (r.factorial : ℝ≥0∞)⁻¹*∑o : T.Orbit g n r,
        PairShape.classifiedWindowPairStratumSum (SB:=SB) A hcA (T.cut o)
          (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
          leading (DisjointSourceWindow.pairRootCap R S j k) R S j k f q X):=
    measurable_const.mul (hSumMeas r)
  refine ⟨?_,?_⟩
  · rw [he]
    exact Finset.measurable_sum _ (fun r _hr=>hOuterMeas r)
  · rw [he,lintegral_finsetSum _ (fun r _hr=>hOuterMeas r)]
    apply Finset.sum_congr rfl
    intro r _hr
    rw [lintegral_const_mul _ (hSumMeas r),lintegral_finsetSum _ (fun o _ho=>hMeas r o)]
    apply congrArg (fun v : ℝ≥0∞=>(r.factorial : ℝ≥0∞)⁻¹*v)
    exact Finset.sum_congr rfl (fun o _ho=>(hLaw r o).2.2)

section ExplicitLift

variable (lift : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (lift X).group)

/-- The physical ordered window sum with the coherent lift and cusp labels displayed. -/
def nonleadingDisjointWindowSumAtLift (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (2 * (DisjointSourceWindow.pairRootCap R S j k + 2) + 1),
    (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' sigma : Window (A.model g n X) r (DisjointSourceWindow.pairCurveWindow R S j k),
        PairShape.nonleadingWindowPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hstable X) (lift X) (labels X)
          (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩

end ExplicitLift

/-- The physical ordered two-carrier sum on the original nonleading stratum. -/
def originalNonleadingDisjointWindowSum (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (2 * (DisjointSourceWindow.pairRootCap R S j k + 2) + 1),
    (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' sigma : Window (A.model g n X) r (DisjointSourceWindow.pairCurveWindow R S j k),
        PairShape.nonleadingWindowPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface) (beta X)
          (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩

/-- The same nonleading count on the certified original WP lift. -/
def originalWPNonleadingDisjointWindowSum (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  nonleadingDisjointWindowSumAtLift (SB := SB) A hcA (hstable := hstable)
    (chosenWPLift W0 g n hstable) (WP.V5.RawFibre.sourceCuspEquivAtWPLift W0 g n hstable) R S j k f q X

theorem original_nonleading_disjoint_window_wp_formula
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalNonleadingDisjointWindowSum (SB:=SB) A hcA beta hstable R S j k f q) ∧
    (∫⁻X,originalNonleadingDisjointWindowSum (SB:=SB) A hcA beta hstable R S j k f q X
        ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤DisjointSourceWindow.pairCurveWindow R S j k},
            (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
              OrderedPairCut.nonleadingPairObservable W0 S0 (T.cut o) (T.cut_stable o)
                (DisjointSourceWindow.pairRootCap R S j k) R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=
  original_pair_stratum_window_wp_formula A T hcA beta hstable W0 S0
    hLabels h11 h20 false R S j k f hf q hq

end WP.V5.Stage1.GlobalPairWP
