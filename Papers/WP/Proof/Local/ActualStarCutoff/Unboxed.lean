import Papers.WP.Proof.Local.ActualStarCutoff.PositiveOrthant

/-! The full genuine actual cut law instantiated with the proved actual
carrier-fibre observable, without arbitrary-root invariance assumptions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ActualStarCutoff
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.CutSupport
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The actual full-support carrier observable has exactly the SAME
positive-orthant NN outer integral as on its original source box. The
physical Jacobian appears once; every source child measure stays full and
unnormalized. This is proved from the actual annulus law, not a new bound. -/
theorem actual_carrier_positive_orthant_eq_box (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 (∫⁻x:PositiveLengths r,
   (∫⁻Y:PieceTuple (G:=G) D x.val,carrierObservable W0 S D st M R j f hf ⟨x,Y⟩
     ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=
 (∫⁻x:PositiveLengths r in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
   (∫⁻Y:PieceTuple (G:=G) D x.val,carrierObservable W0 S D st M R j f hf ⟨x,Y⟩
     ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure):=by
 let L:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let K:=fun x:PositiveLengths r=>
   (∫⁻Y:PieceTuple (G:=G) D x.val,carrierObservable W0 S D st M R j f hf ⟨x,Y⟩
     ∂pieceWP (G:=G) D x.val)*∏e,ENNReal.ofReal (x.val e)
 let box:Set (PositiveLengths r):={x|∀e,x.val e≤L}
 have hbox:MeasurableSet box:=by
   have he:box=⋂e:Fin r,{x:PositiveLengths r|x.val e≤L}:=by ext x;simp [box]
   rw [he]
   exact MeasurableSet.iInter (fun e=>measurableSet_le
     ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
 have hz:=actual_outside_inner_ae_zero A hcA W0 S D beta st hg
   hLabels h11 h20 hConnected hEuler M R hR j f hf
 have he:K=ᵐ[positiveLengthMeasure] box.indicator K:=by
   filter_upwards [hz] with x hx
   by_cases hb:x∈box
   · exact (Set.indicator_of_mem hb K).symm
   · have hBad:∃e:Fin r,L<x.val e:=by
       have hn:¬∀e,x.val e≤L:=hb
       obtain ⟨e,he⟩:=not_forall.mp hn
       exact ⟨e,lt_of_not_ge he⟩
     have hI:(∫⁻Y:PieceTuple (G:=G) D x.val,
       carrierObservable W0 S D st M R j f hf ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=0:=by
       have hB:∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e:=hBad
       simpa only [outsideObservable,ite_eq_left hB,Pi.zero_apply] using hx
     rw [Set.indicator_of_notMem hb]
     exact mul_eq_zero_of_left hI _
 exact (lintegral_congr_ae he).trans (lintegral_indicator hbox K)

end WP.V5.ActualStarCutoff
