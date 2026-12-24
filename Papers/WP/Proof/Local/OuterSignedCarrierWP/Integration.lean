import Papers.WP.Proof.Local.OuterSignedCarrierWP.Signed
import Papers.WP.Proof.Local.OuterSignedCarrierWP.CataloguePartition

/-! Exact actual full-child WP integral formula for the original positive
order source, and the signed bounded-window version via proved finite NN
parts. Edge factorials and full orbifold index are kept literally. The
later physical-slot/graph-series regrouping is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CoherentLift WP.V5.CutRootWP WP.V5.CutSupport WP.V5.NativeRootBudget
open WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA}{g n:ℕ}(hg:WP.Stable g n)
  (T:MulticurveTopology.{u,v,w,z} G H)
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

def cutRootIntegral (r:ℕ)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) : ℝ≥0∞ :=
  ∑o:T.Orbit g n r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
    ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
      (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
        carrierObservable W0 S (T.cut o) (T.cut_stable o) (rootCap R j) R j f hf
          ⟨x,Y⟩ ∂pieceWP (G:=G) (T.cut o) x.val)*
        ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

def cutIntegral (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) : ℝ≥0∞ :=
  ∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*cutRootIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S r R j f hf

variable
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (hLabels:SourceLabelsAgree A hcA beta W0 hg)
  (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))

include beta hLabels h11 h20 in
/-- Exact source-to-full-child integration, after the OWN true carrier
record bijection and OWN universal perimeter/type cutoffs. There is no
extra length box hypothesis, no weak-T orbit membership, and no assumed
root invariance: the observable sums ALL legitimate roots. -/
theorem sourceNN_wp_eq_cutIntegral (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    (∫⁻X,sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j f
      ∂G.wpMeasure g n (fun _=>0))=cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j f hf := by
  have hLaw(r:ℕ):Measurable (actualOrderedRootSum (SB:=SB) A hcA beta hg
      (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f) ∧
      (∫⁻X,actualOrderedRootSum (SB:=SB) A hcA beta hg
        (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f X
          ∂G.wpMeasure g n (fun _=>0))=cutRootIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S r R j f hf:=by
    obtain ⟨_F,_hF,h⟩:=actual_ordered_root_wp_integration A T hcA W0 S beta hg
      (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) hLabels h11 h20 (r:=r)
    exact ⟨(h R hR j f hf).1,(h R hR j f hf).2.2⟩
  calc
    _=∫⁻X,∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*
        actualOrderedRootSum (SB:=SB) A hcA beta hg
          (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (r:=r) R j f X
            ∂G.wpMeasure g n (fun _=>0):=
      lintegral_congr (sourceNN_eq_actual_cuts (SB:=SB) A hcA beta hg R hR j hj f hf)
    _= _ :=by
      rw [lintegral_finsetSum _ (fun r _=>(hLaw r).1.const_mul _)]
      apply Finset.sum_congr rfl
      intro r _hr
      rw [lintegral_const_mul _ (hLaw r).1,(hLaw r).2]

include beta hLabels h11 h20 in
/-- BOTH full-child NN integrals are genuinely finite before subtraction;
their difference equals the original actual signed WP expectation. This
does not yet convert edge factorials to physical-slot graph coefficients. -/
theorem sourceSigned_wp_eq_cut_parts (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
    (f:WindowTuple R j→ℝ)(hf:Measurable f)(C:ℝ)(hC:0≤C)(hfC:∀a,|f a|≤C) :
    let fp:=fun a=>ENNReal.ofReal (extendWindowTest f a)
    let fn:=fun a=>ENNReal.ofReal (-extendWindowTest f a)
    cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j fp (measurable_extendWindowTest f hf).ennreal_ofReal≠⊤ ∧
    cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j fn (measurable_extendWindowTest f hf).neg.ennreal_ofReal≠⊤ ∧
    (∫X,sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      R j (extendWindowTest f) ∂G.wpMeasure g n (fun _=>0))=
      (cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j fp (measurable_extendWindowTest f hf).ennreal_ofReal).toReal-
      (cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j fn (measurable_extendWindowTest f hf).neg.ennreal_ofReal).toReal := by
  dsimp only
  have hbound:∀a,|extendWindowTest f a|≤C:=fun a=>by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  have hp:=sourceNN_wp_eq_cutIntegral (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (extendWindowTest f a)) (measurable_extendWindowTest f hf).ennreal_ofReal
  have hn:=sourceNN_wp_eq_cutIntegral (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (-extendWindowTest f a)) (measurable_extendWindowTest f hf).neg.ennreal_ofReal
  refine ⟨?_,?_,?_⟩
  · rw [←hp]
    exact sourceNN_wp_finite (SB:=SB) A hcA hg R hR j _ (ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (fun a=>ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hbound a)))
  · rw [←hn]
    exact sourceNN_wp_finite (SB:=SB) A hcA hg R hR j _ (ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (fun a=>ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hbound a)))
  · rw [sourceSigned_wp_parts (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj f hf C hC hfC,hp,hn]

end WP.V5.OuterSigned
