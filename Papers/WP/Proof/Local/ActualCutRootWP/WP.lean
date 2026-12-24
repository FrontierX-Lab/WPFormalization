import Papers.WP.Proof.Local.ActualCutRootWP.Classified

/-! Actual NN rooted-cut WP integration, using the OWN geometric family
and the approved generic full-child classical law. Numerical T is only
an isomorphism catalogue. No old orbitMem/cut realization is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.CutRootWP
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.Geometry.HyperbolicCusps
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H)
  (T:MulticurveTopology.{u,v,w,z} G H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S:ClassicalBorderedSlices W0)
  {g n r:ℕ}
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (hg:WP.Stable g n) (W:ℝ)

/-- ONE fully identified family for EVERY numerical cut representative
precedes ALL tuple radii/orders/tests. The actual source root sum is
measurable and satisfies the exact full-G child-product formula, retaining
ALL legitimate roots, full orientation index and ONE physical Jacobian. -/
theorem actual_ordered_root_wp_integration
    (hLabels:SourceLabelsAgree A hcA beta W0 hg)
    (h11:(g,n)≠(1,1)) (h20:(g,n)≠(2,0)) :
    ∃F:∀o:T.Orbit g n r,∀p:ActualPoint A hcA beta (T.cut o) W,
        PieceTuple (G:=G) (T.cut o) (actualLengths A hcA beta (T.cut o) W p).val,
      (∀o,PointwiseReindexedFamily A hcA beta (T.cut o) W W0 S (T.cut_stable o) (F o)) ∧
      ∀(R:ℝ),0≤R→∀(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f),
        Measurable (actualOrderedRootSum (SB:=SB) A hcA beta hg W (r:=r) R j f) ∧
        (∀o:T.Orbit g n r,Measurable (fun x:PositiveLengths r=>
          ∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
            carrierObservable W0 S (T.cut o) (T.cut_stable o) (NativeRootBudget.rootCap R j) R j f hf
              ⟨x,Y⟩ ∂pieceWP (G:=G) (T.cut o) x.val)) ∧
        (∫⁻X,actualOrderedRootSum (SB:=SB) A hcA beta hg W (r:=r) R j f X
            ∂G.wpMeasure g n (fun _=>0))=
          ∑o:T.Orbit g n r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
            ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
              (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
                carrierObservable W0 S (T.cut o) (T.cut_stable o) (NativeRootBudget.rootCap R j) R j f hf
                  ⟨x,Y⟩ ∂pieceWP (G:=G) (T.cut o) x.val)*
                ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  have hex(o:T.Orbit g n r):=actual_carrier_observable_disintegration A hcA W0 S (T.cut o) W beta
    (T.cut_stable o) hg hLabels h11 h20 (T.cut_connected o) (T.cut_euler o)
  choose F hF hLaw using hex
  refine ⟨F,hF,?_⟩
  intro R hR j f hf
  have hm(o:T.Orbit g n r):= (hLaw o (NativeRootBudget.rootCap R j) R j f hf).1
  have he:actualOrderedRootSum (SB:=SB) A hcA beta hg W (r:=r) R j f=
      fun X=>∑o:T.Orbit g n r,trueShapeSum A hcA beta (T.cut o) W W0 S (T.cut_stable o) (F o)
        (carrierObservable W0 S (T.cut o) (T.cut_stable o) (NativeRootBudget.rootCap R j) R j f hf) X:=
    funext (actual_ordered_roots_classified A T hcA W0 S beta hg W F hF R hR j f hf)
  refine ⟨?_,fun o=>(hLaw o (NativeRootBudget.rootCap R j) R j f hf).2.1,?_⟩
  · rw [he]
    exact Finset.measurable_sum _ (fun o _=>hm o)
  · rw [he,lintegral_finsetSum _ (fun o _=>hm o)]
    exact Finset.sum_congr rfl (fun o _=>(hLaw o (NativeRootBudget.rootCap R j) R j f hf).2.2)

end WP.V5.CutRootWP
