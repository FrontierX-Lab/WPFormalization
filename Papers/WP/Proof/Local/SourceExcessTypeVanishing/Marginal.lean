import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Disintegration
import Papers.WP.Proof.Local.SourceSignedCutIntegral.Parts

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

/-- Lebesgue-a.e. physical vector, the NN marginal of EVERY high child
vanishes. The positive physical Jacobian is cancelled pointwise. -/
theorem excess_component_piece_ae_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (c:Fin D.components)(hHigh:rootCap R j+2<2*D.genus c+D.boundaryCount c):
 ∀ᵐx:PositiveLengths r ∂positiveLengthMeasure.restrict {x|∀e,x.val e≤W},
  (∫⁻Y:PieceTuple (G:=G) D x.val,componentFibre W0 S D st R j f hf c ⟨x,Y⟩
   ∂pieceWP (G:=G) D x.val)=0:=by
 obtain ⟨F,hF,hLaw⟩:=WP.V5.ReindexedCut.actual_genuine_child_integration
  A hcA W0 S D W beta st hg hLabels h11 h20 hConnected hEuler
 have hM:=(hLaw (excessObservable W0 S D st R j f hf)
  (measurable_excessObservable W0 S D st R j f hf)
  (excessObservable_invariant W0 S D st R j f hf)).2.1
 have hJ:Measurable (fun x:PositiveLengths r=>∏e,ENNReal.ofReal (x.val e)):=by
  exact Finset.measurable_prod _ (fun e _=>
   ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
 have hZero:=excess_piece_WP_product_integral_zero A hcA W0 S D W beta st hg
  hLabels h11 h20 hConnected hEuler R hR j f hf
 have ha:=(lintegral_eq_zero_iff (hM.mul hJ)).mp hZero
 filter_upwards [ha] with x hx
 have hj:(∏e,ENNReal.ofReal (x.val e))≠0:=Finset.prod_ne_zero_iff.mpr
  (fun e _=>ENNReal.ofReal_ne_zero_iff.mpr (x.property e))
 have hi:=(mul_eq_zero.mp hx).resolve_right hj
 apply le_antisymm ?_ (show (0:ℝ≥0∞)≤_ from bot_le)
 apply le_trans (lintegral_mono ?_) (le_of_eq hi)
 intro Y
 unfold excessObservable
 have hs:=Finset.single_le_sum (f:=fun d:Fin D.components=>
  if rootCap R j+2<2*D.genus d+D.boundaryCount d then
   componentFibre W0 S D st R j f hf d ⟨x,Y⟩ else 0) (fun _ _=>bot_le) (Finset.mem_univ c)
 simpa only [ite_eq_left hHigh] using hs

/-- Finite unnormalized products do not lose a nonzero marginal when the
OTHER actual component masses are positive. No probability normalization. -/
theorem pi_lintegral_zero_marginal {ι:Type*}[Fintype ι][DecidableEq ι]
 {X:ι→Type*}[∀i,MeasurableSpace (X i)](mu:∀i,Measure (X i))
 [∀i,IsFiniteMeasure (mu i)](c:ι)(q:X c→ℝ≥0∞)(hq:Measurable q)
 (hm:∀i,i≠c→mu i univ≠0)
 (hz:(∫⁻Y:∀i,X i,q (Y c) ∂Measure.pi mu)=0):
 (∫⁻Y,q Y ∂mu c)=0:=by
 have he:(∫⁻Y:∀i,X i,q (Y c) ∂Measure.pi mu)=
   (∏i∈Finset.univ.erase c,mu i univ)*(∫⁻Y,q Y ∂mu c):=by
  rw [←lintegral_map hq (measurable_pi_apply c),Measure.pi_map_eval,lintegral_smul_measure]
  rfl
 rw [he] at hz
 exact (mul_eq_zero.mp hz).resolve_left
  (Finset.prod_ne_zero_iff.mpr (fun i hi=>hm i (Finset.mem_erase.mp hi).1))

end WP.V5.ExcessTypes
