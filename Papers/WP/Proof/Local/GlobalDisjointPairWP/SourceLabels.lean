import Papers.WP.Proof.Local.GlobalDisjointPairWP.Integration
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
  (hstable : WP.Stable g n)



variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)


/-- Full original physical pair WP formula with the SAME original source
cusp labels constructed internally. The conclusion contains only normal
source/moduli inputs and the actual physical observable; no computed-SL
labelling or result premise is present in its formal TYPE. -/
theorem original_disjoint_pair_wp_formula_source_labels
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalDisjointPairSum (SB:=SB) A hcA hstable R S j k f q) ∧
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hstable R S j k f q X
        ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤DisjointSourceWindow.pairCurveWindow R S j k},
            (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
              OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o)
                (DisjointSourceWindow.pairRootCap R S j k) R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hstable
  have hLabels : SourceLabelsAgree A hcA beta W0 hstable:=
    fun X i=>WP.V5.RawFibre.sourceCuspEquiv_labels W0 g n hstable X i
  exact original_disjoint_pair_wp_formula A T hcA beta hstable W0 S0
    hLabels h11 h20 R S hR hS j k f hf q hq

end WP.V5.Stage1.GlobalPairWP
