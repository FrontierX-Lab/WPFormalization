import Papers.WP.Proof.Local.TwoCarrierCoupledUnboxing.Annulus

/-! The full genuine actual cut law instantiated with the proved actual
carrier-fibre observable, without arbitrary-root invariance assumptions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ActualPairUnbox
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.CutSupport
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The positive physical boxes form a genuine exhaustive family, also
for r=0. This does not require any cut or WP assumption. -/
theorem positive_lengths_bounded (x:PositiveLengths r):
 ∃N:ℕ,∀e:Fin r,x.val e≤(N:ℝ):=by
 obtain ⟨N,hN⟩:=exists_nat_gt (∑e:Fin r,|x.val e|)
 refine ⟨N,fun e=>?_⟩
 exact ((le_abs_self _).trans (Finset.single_le_sum (fun d _=>abs_nonneg (x.val d))
   (Finset.mem_univ e))).trans hN.le

/-- Actual annulus zero extends to the whole positive orthant by a
countable exhaustion. It is an AE theorem on the original length measure,
not an assumed support condition or a generic gluing existence premise. -/
theorem actual_outside_inner_ae_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
 (fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
   outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq
     ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)=ᵐ[positiveLengthMeasure] 0:=by
 let I:=fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
   outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq
     ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val
 have hI:Measurable I:=measurable_actual_outside_inner A hcA W0 Slices D beta st hg
   hLabels h11 h20 hConnected hEuler M R S j k f hf q hq
 have hJ:Measurable (fun x:PositiveLengths r=>∏e,ENNReal.ofReal (x.val e)):=by
   apply Finset.measurable_prod
   intro e _
   exact ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal
 have hz:∀N:ℕ,∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,
     (∀e,x.val e≤(N:ℝ))→I x*(∏e,ENNReal.ofReal (x.val e))=0:=by
   intro N
   have hbox:MeasurableSet {x:PositiveLengths r|∀e,x.val e≤(N:ℝ)}:=by
     have he:{x:PositiveLengths r|∀e,x.val e≤(N:ℝ)}=
         ⋂e:Fin r,{x:PositiveLengths r|x.val e≤(N:ℝ)}:=by ext x;simp
     rw [he]
     exact MeasurableSet.iInter (fun e=>measurableSet_le
       ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
   apply (setLIntegral_eq_zero_iff hbox (hI.mul hJ)).mp
   exact actual_outside_integral_zero A hcA W0 Slices D (N:ℝ) beta st hg
     hLabels h11 h20 hConnected hEuler M R S hR hS j k f hf q hq
 have hall:∀ᵐx:PositiveLengths r ∂positiveLengthMeasure,∀N:ℕ,
     (∀e,x.val e≤(N:ℝ))→I x*(∏e,ENNReal.ofReal (x.val e))=0:=
   ae_all_iff.mpr hz
 filter_upwards [hall] with x hx
 obtain ⟨N,hN⟩:=positive_lengths_bounded x
 have hzero:=hx N hN
 have hpos:(∏e:Fin r,ENNReal.ofReal (x.val e))≠0:=by
   apply Finset.prod_ne_zero_iff.mpr
   intro e _
   exact ne_of_gt (ENNReal.ofReal_pos.mpr (x.property e))
 exact (mul_eq_zero.mp hzero).resolve_right hpos

end WP.V5.ActualPairUnbox
