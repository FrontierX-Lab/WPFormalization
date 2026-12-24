import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Actual

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ExcessTypes
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {g n r:ℕ}(D:MulticurveCutData n r)(W:ℝ)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
  (chosenSourceLift (A.model g n X).surface).group)
 (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- A source-facing consequence of the actual FN law and the proved
actual-child root budget. The whole product WP measure is unnormalized,
and the full original stabilizer and ONE physical Jacobian are retained. -/
theorem excess_piece_WP_product_integral_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 (∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
   (∫⁻Y:PieceTuple (G:=G) D x.val,excessObservable W0 S D st R j f hf ⟨x,Y⟩
    ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=0:=by
 obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
  A hcA W0 S D W beta st hg hLabels h11 h20 hConnected hEuler
 have hPoint:∀p:ActualPoint A hcA beta D W,
  excessObservable W0 S D st R j f hf (decode A hcA beta D W W0 S st F p)=0:=
   identified_excess_zero A hcA W0 S D W beta st hg F hF R hR j f hf
 have hSum:∀X:G.Moduli g n (fun _=>0),
  trueShapeSum A hcA beta D W W0 S st F (excessObservable W0 S D st R j f hf) X=0:=by
   intro X
   unfold trueShapeSum
   apply ENNReal.tsum_eq_zero.mpr
   intro sigma
   split_ifs with h
   · exact hPoint ⟨X,sigma,h⟩
   · rfl
 have h:=(hLaw (excessObservable W0 S D st R j f hf)
  (measurable_excessObservable W0 S D st R j f hf)
  (excessObservable_invariant W0 S D st R j f hf)).2.2
 have hFun:(trueShapeSum A hcA beta D W W0 S st F (excessObservable W0 S D st R j f hf))=
   fun _=>0:=funext hSum
 rw [hFun,lintegral_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left (by simp)

end WP.V5.ExcessTypes
