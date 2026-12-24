import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Spatial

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
open WP.V5.Stage1.PairTypedChild
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n : ℕ}
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable : WP.Stable g n)



variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)


/-- Full unnormalized WP formula for the ORIGINAL geometrically typed disjoint pair
statistic. Actual source/root/window budgets, once-only numerical catalogue,
ONE normally identified child family and finite integration are all proved
internally. The original edge factorial, orientation index and SINGLE
length-twist Jacobian are retained; the fixed-slot quotient is supplied by the next kernel theorem, not assumed here. -/
theorem original_typed_pair_wp_formula
    (k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k f q) ∧
    (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k f q X
        ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤DisjointSourceWindow.pairCurveWindow R S j k},
            (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
              typedPairObservable W0 S0 (T.cut o) (T.cut_stable o)
                (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=by
  have hLaw (r : ℕ) (o : T.Orbit g n r):=
    actual_typed_descriptor_window_disintegration A hcA W0 S0 (T.cut o)
      (DisjointSourceWindow.pairCurveWindow R S j k) beta (T.cut_stable o) hstable
      hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
      (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f hf q hq
  have hMeas (r : ℕ) (o : T.Orbit g n r) := (hLaw r o).1
  have hSumMeas (r : ℕ) : Measurable (fun X : G.Moduli g n (fun _=>0)=>
      ∑o : T.Orbit g n r,classifiedTypedWindowPairSum (SB:=SB) A hcA (T.cut o)
        (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
        (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f q X):=by
    exact Finset.measurable_sum _ (fun o _ho=>hMeas r o)
  have he : originalTypedPairSum (SB:=SB) A hcA beta hstable k1 k2 tg ta R S j k f q=
      fun X=>∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),
        (r.factorial : ℝ≥0∞)⁻¹*
          ∑o : T.Orbit g n r,classifiedTypedWindowPairSum (SB:=SB) A hcA (T.cut o)
            (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
            (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f q X:=by
    funext X
    exact original_typed_classified_finite_expansion (SB:=SB) A T hcA beta hstable
      k1 k2 tg ta R S hR hS j k f hf q hq X
  have hOuterMeas (r : ℕ) : Measurable (fun X : G.Moduli g n (fun _=>0)=>
      (r.factorial : ℝ≥0∞)⁻¹*∑o : T.Orbit g n r,
        classifiedTypedWindowPairSum (SB:=SB) A hcA (T.cut o)
          (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
          (DisjointSourceWindow.pairRootCap R S j k) k1 k2 tg ta R S j k f q X):=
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

end WP.V5.Stage1.PairTypedWP
