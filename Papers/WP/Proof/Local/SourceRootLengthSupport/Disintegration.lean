import Papers.WP.Proof.Local.SourceRootLengthSupport.Identified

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
namespace WP.V5.RootLength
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

/-- On a long physical vector the SAME actual legitimate root has zero
NN WP marginal, for Lebesgue-a.e. vector in EVERY larger finite box. -/
theorem bad_length_component_piece_ae_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (c:Fin D.components)(hc:legitimateRoot D M c):
 ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
  (∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e)→
   (∫⁻Y:PieceTuple (G:=G) D x.val,componentFibre W0 S D st R j f hf c ⟨x,Y⟩
     ∂pieceWP (G:=G) D x.val)=0:=by
 obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
  A hcA W0 S D W beta st hg hLabels h11 h20 hConnected hEuler
 have hPoint:=identified_badLengthObservable_zero A hcA W0 S D W beta st hg F hF M R hR j f hf
 have hSum:∀X:G.Moduli g n (fun _=>0),
  trueShapeSum A hcA beta D W W0 S st F (badLengthObservable W0 S D st M R j f hf) X=0:=by
   intro X
   unfold trueShapeSum
   apply ENNReal.tsum_eq_zero.mpr
   intro sigma
   split_ifs with h
   · exact hPoint ⟨X,sigma,h⟩
   · rfl
 have hL:=hLaw (badLengthObservable W0 S D st M R j f hf)
  (measurable_badLengthObservable W0 S D st M R j f hf)
  (badLengthObservable_invariant W0 S D st M R j f hf)
 have hFun:(trueShapeSum A hcA beta D W W0 S st F (badLengthObservable W0 S D st M R j f hf))=
   fun _=>0:=funext hSum
 have hEq:=hL.2.2
 rw [hFun,lintegral_zero] at hEq
 have hZero: (∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
  (∫⁻Y:PieceTuple (G:=G) D x.val,badLengthObservable W0 S D st M R j f hf ⟨x,Y⟩
   ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=0:=
  (mul_eq_zero.mp hEq.symm).resolve_left (by simp)
 have hJ:Measurable (fun x:PositiveLengths r=>∏e,ENNReal.ofReal (x.val e)):=
  Finset.measurable_prod _ (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
 have ha:=(lintegral_eq_zero_iff (hL.2.1.mul hJ)).mp hZero
 filter_upwards [ha] with x hx
 intro hb
 have hj:(∏e,ENNReal.ofReal (x.val e))≠0:=Finset.prod_ne_zero_iff.mpr
  (fun e _=>ENNReal.ofReal_ne_zero_iff.mpr (x.property e))
 have hi:=(mul_eq_zero.mp hx).resolve_right hj
 have hpsi:∀Y:PieceTuple (G:=G) D x.val,
  badLengthObservable W0 S D st M R j f hf ⟨x,Y⟩=carrierObservable W0 S D st M R j f hf ⟨x,Y⟩:=by
   intro Y
   exact ite_eq_left hb
 have hz:(∫⁻Y:PieceTuple (G:=G) D x.val,carrierObservable W0 S D st M R j f hf ⟨x,Y⟩
   ∂pieceWP (G:=G) D x.val)=0:=by simpa only [hpsi] using hi
 apply le_antisymm ?_ (show (0:ℝ≥0∞)≤_ from bot_le)
 apply le_trans (lintegral_mono ?_) (le_of_eq hz)
 intro Y
 unfold carrierObservable
 have hs:=Finset.single_le_sum (f:=fun d:Fin D.components=>
  if legitimateRoot D M d then componentFibre W0 S D st R j f hf d ⟨x,Y⟩ else 0)
   (fun _ _=>bot_le) (Finset.mem_univ c)
 simpa only [ite_eq_left hc] using hs

end WP.V5.RootLength
