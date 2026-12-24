import Papers.WP.Proof.Local.ActualFactorialConcentration.Parts
import Papers.WP.Proof.Local.RawRootedFibre.Integrals

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.NonannularSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CarrierIntegrability WP.V5.RawFibre WP.V5.FiniteMean
open WP.V5.Local.FixedTuple WP.V5.OuterSigned
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.FactorialConcentration

/-- The actual signed finite primitive sum is pointwise linear on the SAME
frame quotient. No integrability or statistical conclusion is an input. -/
theorem signedQuotientTupleSum_sub (Gamma:SurfaceGroup)(R:ℝ)(j:ℕ)
    (S:Set (PrimitiveDeckTuple Gamma j))(hS:ConjugationInvariant Gamma j S)
    (f q:(Fin j→PSL2)→ℝ)(fr:FrameBundle Gamma):
    signedQuotientTupleSum Gamma R j S hS (fun a=>f a-q a) fr=
      signedQuotientTupleSum Gamma R j S hS f fr-
      signedQuotientTupleSum Gamma R j S hS q fr := by
  induction fr using Quotient.inductionOn with
  | h x =>
    change signedQuotientTupleSum Gamma R j S hS (fun a=>f a-q a) (frameProjection Gamma x)=
      signedQuotientTupleSum Gamma R j S hS f (frameProjection Gamma x)-
      signedQuotientTupleSum Gamma R j S hS q (frameProjection Gamma x)
    rw [signedQuotientTupleSum_projection,signedQuotientTupleSum_projection,
      signedQuotientTupleSum_projection,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _ht
    split_ifs <;> simp

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
  {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- Positive and negative parts retain the literal original source surface,
window and factorial order, with both frame integrals genuinely integrable. -/
theorem actual_sourceSigned_parts (SB:SourceBundle A hc)
    {g n:ℕ}(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:BorelWindowTest R j):
    WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
      (SB.regularity g n hs X) R j (extendWindowTest f.val)=
    WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
      (SB.regularity g n hs X) R j (extendWindowTest (positiveTest f).val)-
    WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
      (SB.regularity g n hs X) R j (extendWindowTest (negativeTest f).val) := by
  let B:=A.model g n X
  let h:=SB.regularity g n hs X
  let Gamma:=sourceGroup B.surface h
  let Ev:=nonannularEvent B (hc g n X) h j
  let hEv:=nonannularEvent_invariant B (hc g n X) h j
  let fp:=extendWindowTest (positiveTest f).val
  let fn:=extendWindowTest (negativeTest f).val
  have hp : Integrable (signedQuotientTupleSum Gamma R j Ev hEv fp)
      (frameMeasure Gamma) := by
    obtain ⟨C,hC,hb⟩:=(positiveTest f).property.2
    apply (WP.V5.OuterSigned.sourceSigned_parts B (hc g n X) h
      (chosenSourceLift B.surface) R hR j fp
      (measurable_extendWindowTest _ (positiveTest f).property.1) C ?_).1
    intro a
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound (positiveTest f).val C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hb t) a
  have hn : Integrable (signedQuotientTupleSum Gamma R j Ev hEv fn)
      (frameMeasure Gamma) := by
    obtain ⟨C,hC,hb⟩:=(negativeTest f).property.2
    apply (WP.V5.OuterSigned.sourceSigned_parts B (hc g n X) h
      (chosenSourceLift B.surface) R hR j fn
      (measurable_extendWindowTest _ (negativeTest f).property.1) C ?_).1
    intro a
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound (negativeTest f).val C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hb t) a
  have he : extendWindowTest f.val=(fun a=>fp a-fn a) := by
    funext a
    simp only [fp,fn,extend_positiveTest,extend_negativeTest]
    by_cases ha:0≤extendWindowTest f.val a
    · rw [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]
      ring
    · have ha':extendWindowTest f.val a≤0:=le_of_not_ge ha
      rw [max_eq_right ha',max_eq_left (neg_nonneg.mpr ha')]
      ring
  change (∫fr,signedQuotientTupleSum Gamma R j Ev hEv (extendWindowTest f.val) fr
    ∂frameMeasure Gamma)=_
  rw [he]
  simp_rw [signedQuotientTupleSum_sub]
  exact integral_sub hp hn

/-- The original physical-area nonannular statistic is the difference of
the two actual nonnegative test statistics, on every original WP point. -/
theorem originalNonannularStatistic_parts (SB:SourceBundle A hc)
    {g n:ℕ}(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:BorelWindowTest R j):
    originalNonannularStatistic SB hs X R j f.val=
      originalNonannularStatistic SB hs X R j (positiveTest f).val-
      originalNonannularStatistic SB hs X R j (negativeTest f).val := by
  unfold originalNonannularStatistic
  rw [actual_sourceSigned_parts SB hs X R hR j f,sub_div]

end WP.V5.Local.NonannularSigned
