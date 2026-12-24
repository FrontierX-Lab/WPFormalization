import Papers.WP.Proof.Local.TwoCarrierCoupledUnboxing.ActualZero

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

/-- Joint outer measurability is supplied by the same generic law for
an OWN-produced family, without declaring that selector measurable. -/
theorem measurable_actual_outside_inner (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
 Measurable (fun x:PositiveLengths r=>∫⁻Y:PieceTuple (G:=G) D x.val,
   outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq
     ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val):=by
 obtain ⟨F,_hF,hLaw⟩:=ReindexedCut.actual_genuine_child_integration
   A hcA W0 Slices D (0:ℝ) beta st hg hLabels h11 h20 hConnected hEuler
 exact (hLaw
   (outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq)
   (measurable_outsideObservable W0 Slices D st _ M R S j k f hf q hq)
   (outsideObservable_invariant W0 Slices D st _ M R S j k f hf q hq)).2.1

/-- Every finite outer annulus has actual NN WP mass zero. The proof uses
SAME true native cuts, the OWN pointwise zero theorem, and the already
approved full-aut invariant child-cut law. No generic gluing existence,
WP support/integrability bound, or paper cutoff is added as a premise. -/
theorem actual_outside_integral_zero (hg:WP.Stable g n)
 (hLabels:SourceLabelsAgree A hcA beta W0 hg)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (hConnected:D.ConnectedWithin Finset.univ)
 (hEuler:(∑c,D.genus c)+r+1=g+D.components)
 (M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
 (∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
   (∫⁻Y:PieceTuple (G:=G) D x.val,
     outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq
       ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val)*
     ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)=0 := by
 obtain ⟨F,hF,hLaw⟩:=ReindexedCut.actual_genuine_child_integration
   A hcA W0 Slices D W beta st hg hLabels h11 h20 hConnected hEuler
 have hx:=hLaw
   (outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq)
   (measurable_outsideObservable W0 Slices D st _ M R S j k f hf q hq)
   (outsideObservable_invariant W0 Slices D st _ M R S j k f hf q hq)
 have hzero:(∫⁻X,trueShapeSum A hcA beta D W W0 Slices st F
   (outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq)
   X ∂G.wpMeasure g n (fun _=>0))=0:=by
   simp_rw [actual_outside_shape_sum_zero A hcA W0 Slices D W beta st hg F hF M R S hR hS j k f hf q hq]
   exact lintegral_zero
 have he:=hx.2.2.symm.trans hzero
 have hi:(D.orientationStabilizerIndex:ℝ≥0∞)⁻¹≠0:=by
   simp only [ne_eq,ENNReal.inv_eq_zero]
   exact ENNReal.natCast_ne_top _
 exact (mul_eq_zero.mp he).resolve_left hi

end WP.V5.ActualPairUnbox
