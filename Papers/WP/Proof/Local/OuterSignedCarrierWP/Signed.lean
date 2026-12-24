import Papers.WP.Proof.Local.OuterSignedCarrierWP.Outer

/-! Literal original signed source integrals: actual fixed-frame
integrability is supplied before NN-to-real conversion. Outer WP
integrability follows from the same primitive cap and actual WP mass. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability WP.V5.Local.TupleIntegral
open WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

def sourceSigned (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ) : ℝ :=
  ∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
    (nonannularEvent_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h)

/-- Every actual fixed-source signed observable is absolutely integrable,
and its literal integral equals the two finite NN-part integrals. -/
theorem sourceSigned_parts (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface)(l:SL2Lift (sourceDeck B.surface))
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ)(hf:Measurable f)
    (C:ℝ)(hfC:∀a,|f a|≤C) :
    Integrable (signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
      (nonannularEvent_invariant B hc h j) f) (frameMeasure (sourceGroup B.surface h)) ∧
    sourceSigned B hc h R j f=
      (sourceNN B hc h R j (fun a=>ENNReal.ofReal (f a))).toReal-
      (sourceNN B hc h R j (fun a=>ENNReal.ofReal (-f a))).toReal := by
  have hAbs:=sourceNN_finite B hc h l R hR j (fun a=>ENNReal.ofReal |f a|)
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top (fun a=>ENNReal.ofReal_le_ofReal (hfC a))
  exact signed_integral_parts (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
    (nonannularEvent_invariant B hc h j) f hf _ hAbs

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA}{g n:ℕ}(hg:WP.Stable g n)
  (T:MulticurveTopology.{u,v,w,z} G H)
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (hLabels:SourceLabelsAgree A hcA beta W0 hg)
  (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
  (C:ℝ)(hC:0≤C)(hfC:∀a,|f a|≤C)

include hR hf C hC hfC in
theorem sourceSigned_window_parts (X:G.Moduli g n (fun _=>0)) :
    sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j (extendWindowTest f)=
      (sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j
        (fun a=>ENNReal.ofReal (extendWindowTest f a))).toReal-
      (sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j
        (fun a=>ENNReal.ofReal (-extendWindowTest f a))).toReal := by
  exact (sourceSigned_parts (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
    (chosenSourceLift (A.model g n X).surface) R hR j (extendWindowTest f)
    (measurable_extendWindowTest f hf) C (fun a=>by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
        (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a)).2

include T S hLabels h11 h20 hR hj hf C hC hfC in
/-- The source signed function is Borel on the SAME original WP family;
the geometric family and its choices are internal proof witnesses. -/
theorem measurable_sourceSigned :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>
      sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j (extendWindowTest f)) := by
  have hp:=measurable_sourceNN (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (extendWindowTest f a)) (measurable_extendWindowTest f hf).ennreal_ofReal
  have hn:=measurable_sourceNN (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (-extendWindowTest f a)) (measurable_extendWindowTest f hf).neg.ennreal_ofReal
  have he:=funext (sourceSigned_window_parts (SB:=SB) A hcA hg R hR j f hf C hC hfC)
  rw [he]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal

include T S hLabels h11 h20 hR hj hf C hC hfC in
/-- No outer integrability premise is supplied: BOTH NN parts have finite
actual WP mass from the primitive cap and Gauss--Bonnet. -/
theorem integrable_sourceSigned :
    Integrable (fun X:G.Moduli g n (fun _=>0)=>
      sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X) R j (extendWindowTest f))
        (G.wpMeasure g n (fun _=>0)) := by
  have hbound:∀a,|extendWindowTest f a|≤C:=fun a=>by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  have hp:=integrable_sourceNN_toReal (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (extendWindowTest f a)) (measurable_extendWindowTest f hf).ennreal_ofReal
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (fun a=>ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hbound a)))
  have hn:=integrable_sourceNN_toReal (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj
    (fun a=>ENNReal.ofReal (-extendWindowTest f a)) (measurable_extendWindowTest f hf).neg.ennreal_ofReal
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (fun a=>ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hbound a)))
  have he:=funext (sourceSigned_window_parts (SB:=SB) A hcA hg R hR j f hf C hC hfC)
  rw [he]
  exact hp.sub hn

include T S hLabels h11 h20 hR hj hf C hC hfC in
/-- The actual signed WP integral is the difference of its TWO finite NN
WP integrals. No conditional signed Fubini or default zero is used. -/
theorem sourceSigned_wp_parts :
    (∫X,sourceSigned (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      R j (extendWindowTest f) ∂G.wpMeasure g n (fun _=>0))=
    (∫⁻X,sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      R j (fun a=>ENNReal.ofReal (extendWindowTest f a)) ∂G.wpMeasure g n (fun _=>0)).toReal-
    (∫⁻X,sourceNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) ∂G.wpMeasure g n (fun _=>0)).toReal := by
  have hbound:∀a,|extendWindowTest f a|≤C:=fun a=>by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  let fp:=fun a=>ENNReal.ofReal (extendWindowTest f a)
  let fn:=fun a=>ENNReal.ofReal (-extendWindowTest f a)
  have hp:=measurable_sourceNN (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj fp
    (measurable_extendWindowTest f hf).ennreal_ofReal
  have hn:=measurable_sourceNN (SB:=SB) A hcA hg T W0 S beta hLabels h11 h20 R hR j hj fn
    (measurable_extendWindowTest f hf).neg.ennreal_ofReal
  have hpC:∀a,fp a≤ENNReal.ofReal C:=fun a=>ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (hbound a))
  have hnC:∀a,fn a≤ENNReal.ofReal C:=fun a=>ENNReal.ofReal_le_ofReal
    ((neg_le_abs _).trans (hbound a))
  have hpFin:=sourceNN_wp_finite (SB:=SB) A hcA hg R hR j fp (ENNReal.ofReal C) ENNReal.ofReal_ne_top hpC
  have hnFin:=sourceNN_wp_finite (SB:=SB) A hcA hg R hR j fn (ENNReal.ofReal C) ENNReal.ofReal_ne_top hnC
  have hpInt:=integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpFin
  have hnInt:=integrable_toReal_of_lintegral_ne_top hn.aemeasurable hnFin
  have he:=funext (sourceSigned_window_parts (SB:=SB) A hcA hg R hR j f hf C hC hfC)
  rw [he,integral_sub hpInt hnInt,
    integral_toReal hp.aemeasurable (ae_lt_top hp hpFin),
    integral_toReal hn.aemeasurable (ae_lt_top hn hnFin)]

end WP.V5.OuterSigned
