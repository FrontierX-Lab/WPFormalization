import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Actual
import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Integration

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.PairTypedSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.RawFibre WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1.GlobalPairWP
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairTypedWP WP.V5.Stage1.TrueCutRecording WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hs:WP.Stable g n)
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
 (hLabels:SourceLabelsAgree A hcA beta W0 hs)(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)

include W0 S0 T hLabels h11 h20 hR hS hj hk in
/-- Genuine actual WP integrability and NN-to-real conversion for the
same original fixed-type pair statistic, before signed polarization. -/
theorem original_typed_toReal_integrable
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (C D:ℝ≥0∞)(hC:C≠⊤)(hD:D≠⊤)(hfC:∀a,f a≤C)(hqD:∀a,q a≤D):
    Integrable (fun X=>(originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q X).toReal)
      (wpProbability G g n) ∧
    (∫X,(originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q X).toReal ∂wpProbability G g n)=
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q X ∂wpProbability G g n).toReal:=by
  have hm:=(original_typed_pair_wp_formula A T hcA beta hs W0 S0 k1 k2 tg ta hLabels
    h11 h20 R S hR hS j k f hf q hq).1
  have hfin:=ne_top_of_le_ne_top
    (original_pair_WP_NN_finite (SB:=SB) g n hs R S hR hS j k hj hk f hf q hq C D hC hD hfC hqD)
    (lintegral_mono (original_typed_NN_le_disjoint (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q))
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin,
    integral_toReal hm.aemeasurable (ae_lt_top hm hfin)⟩

include W0 S0 T hLabels h11 h20 hR hS hj hk in
/-- The actual SIGNED fixed-type physical pair statistic is WP integrable,
and its expectation is exactly the four finite original NN moments. No
nonintegrable Bochner default or new desired estimate is used. -/
theorem original_typed_signed_expectation_parts (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Integrable (originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)) (wpProbability G g n) ∧
    (∫X,originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X ∂wpProbability G g n)=
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n).toReal-
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X ∂wpProbability G g n).toReal-
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂wpProbability G g n).toReal+
      (∫⁻X,originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X ∂wpProbability G g n).toReal:=by
  let F:Bool→(Fin j→PSL2)→ℝ≥0∞:=fun b a=>ENNReal.ofReal
    (if b then extendWindowTest f.val a else -extendWindowTest f.val a)
  let Q:Bool→(Fin k→PSL2)→ℝ≥0∞:=fun b a=>ENNReal.ofReal
    (if b then extendWindowTest q.val a else -extendWindowTest q.val a)
  have hFM(b:Bool):Measurable (F b):=by
    cases b
    · exact (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
    · exact (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hQM(b:Bool):Measurable (Q b):=by
    cases b
    · exact (measurable_extendWindowTest q.val q.property.1).neg.ennreal_ofReal
    · exact (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  obtain ⟨C,hC,hfC⟩:=f.property.2
  obtain ⟨D,hD,hqD⟩:=q.property.2
  have hfA(a):|extendWindowTest f.val a|≤C:=by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val C hC
      (fun a=>by simpa only [Real.norm_eq_abs] using hfC a) a
  have hqA(a):|extendWindowTest q.val a|≤D:=by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound q.val D hD
      (fun a=>by simpa only [Real.norm_eq_abs] using hqD a) a
  have hFB(b:Bool):∀a,F b a≤ENNReal.ofReal C:=by
    intro a
    cases b
    · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hfA a))
    · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfA a))
  have hQB(b:Bool):∀a,Q b a≤ENNReal.ofReal D:=by
    intro a
    cases b
    · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hqA a))
    · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hqA a))
  have hi(b c:Bool):=
    original_typed_toReal_integrable W0 S0 T g n hs beta hLabels k1 k2 tg ta h11 h20 R S hR hS j k hj hk
      (F b) (hFM b) (Q c) (hQM c) (ENNReal.ofReal C) (ENNReal.ofReal D)
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hFB b) (hQB c)
  have he:originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val)=fun X=>
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k (F true) (Q true) X).toReal-
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k (F true) (Q false) X).toReal-
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k (F false) (Q true) X).toReal+
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k (F false) (Q false) X).toReal:=by
    funext X
    exact original_typed_signed_parts A hcA beta hs k1 k2 tg ta R S hR hS j k f q X
  refine ⟨?_,?_⟩
  · rw [he]
    exact (((hi true true).1.sub (hi true false).1).sub (hi false true).1).add (hi false false).1
  · rw [he]
    dsimp only
    have hAdd:=integral_add (((hi true true).1.sub (hi true false).1).sub (hi false true).1) (hi false false).1
    have hSub1:=integral_sub ((hi true true).1.sub (hi true false).1) (hi false true).1
    have hSub0:=integral_sub (hi true true).1 (hi true false).1
    simp only [Pi.sub_apply] at hAdd hSub1 hSub0
    rw [hAdd,hSub1,hSub0,(hi true true).2,(hi true false).2,(hi false true).2,(hi false false).2]
    rfl

end WP.V5.Stage1.PairTypedSigned
