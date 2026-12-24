import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Observable
import Papers.WP.Proof.Local.OuterSignedCarrierWP.Integration

/-! The complete physical slot quotient inside the actual original signed
WP expectation. All source-compatible labelling fibres remain present;
no loop/block/orbifold coefficient is silently erased. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualSlots
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.NativeRootBudget WP.V5.OuterSigned
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA}{g n:ℕ}(hg:WP.Stable g n)
  (T:MulticurveTopology.{u,v,w,z} G H)
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

def patternCutRootIntegral (r:ℕ)(R:ℝ)(j:ℕ)(hLarge:rootCap R j+2<g)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) : ℝ≥0∞ :=
  ∑o:T.Orbit g n r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
    ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
      (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
        patternCarrierObservable W0 S (T.cut o) (T.cut_stable o) (rootCap R j) g
          (T.cut_connected o) (T.cut_euler o) hLarge R j f hf ⟨x,Y⟩
            ∂pieceWP (G:=G) (T.cut o) x.val)*
        ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

def patternCutIntegral (R:ℝ)(j:ℕ)(hLarge:rootCap R j+2<g)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) : ℝ≥0∞ :=
  ∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*
    patternCutRootIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S r R j hLarge f hf

/-- The new physical slot quotient is applied INSIDE the SAME actual
full-child WP integral, preserving the original edge factorial/index/Jacobian. -/
theorem patternCutIntegral_eq (R:ℝ)(j:ℕ)(hLarge:rootCap R j+2<g)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j hLarge f hf=
      cutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j f hf := by
  simp only [patternCutIntegral,cutIntegral,patternCutRootIntegral,cutRootIntegral,
    patternCarrierObservable_eq]

variable
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (hLabels:SourceLabelsAgree A hcA beta W0 hg)
  (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))

include beta hLabels h11 h20 in
/-- Original positive-order signed source WP expectation, with actual
physical SLOT k! and ALL compatible patterns inside each child integral.
Both full NN parts are genuinely finite; no extra integrability or box
premise is supplied. The final nominal-pattern/genus/cusp regroup remains
separate, so this does not assert the whole numerical source W.7 formula. -/
theorem original_signed_wp_all_physical_slot_patterns
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
    (f:WindowTuple R j→ℝ)(hf:Measurable f)(C:ℝ)(hC:0≤C)(hfC:∀a,|f a|≤C) :
    let fp:=fun a=>ENNReal.ofReal (extendWindowTest f a)
    let fn:=fun a=>ENNReal.ofReal (-extendWindowTest f a)
    patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j hLarge fp
      (measurable_extendWindowTest f hf).ennreal_ofReal≠⊤ ∧
    patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j hLarge fn
      (measurable_extendWindowTest f hf).neg.ennreal_ofReal≠⊤ ∧
    (∫X,sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      R j (extendWindowTest f) ∂G.wpMeasure g n (fun _=>0))=
      (patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j hLarge fp
        (measurable_extendWindowTest f hf).ennreal_ofReal).toReal-
      (patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hcA T W0 S R j hLarge fn
        (measurable_extendWindowTest f hf).neg.ennreal_ofReal).toReal := by
  simpa only [patternCutIntegral_eq] using
    sourceSigned_wp_eq_cut_parts (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20
      R hR j hj f hf C hC hfC

end WP.V5.ActualSlots
