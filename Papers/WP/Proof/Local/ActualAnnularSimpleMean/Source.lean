import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Signed
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Simple
import Papers.WP.Proof.Local.PositiveTupleExpansion.Cutoff
import Papers.WP.Proof.Local.PositiveTupleSplit.SimpleIndex

/-! Literal unoriented simple-waist contribution on the actual source.
The finite cutoff, actual signed WP integrability and uniform mean are proved. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Stage1.PositiveTupleSplit WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositivePlanar

/-- The original infinite source sum is EXACTLY the actual finite simple
catalogue. Primitive inverse orientations are already inside U; no factor2. -/
theorem source_annular_sum_eq (B:BorderedGeometry.{u,v})(R:ℝ)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ):
 (∑'gamma:SimpleCurve B,hyperbolicSignedFibre (B.curves.length gamma.val)
  (B.curves.representative gamma.val).period_pos R j (extendWindowTest f))=
 actualSimpleSum B R (annularWeight R j f):=by
 let E:{gamma:B.curves.Primitive //gamma∈actualSimpleFamily B R}↪SimpleCurve B:=
  ⟨fun gamma=>⟨gamma.val,((mem_actualSimpleFamily B R _).mp gamma.property).2⟩,
   fun _ _ h=>Subtype.ext (congrArg (fun q:SimpleCurve B=>q.val) h)⟩
 let s:Finset (SimpleCurve B):=Finset.univ.map E
 rw [tsum_eq_sum (s:=s)]
 · change (∑gamma∈Finset.univ.map E,_)=_
   rw [Finset.sum_map]
   calc
    _ = ∑gamma:{gamma:B.curves.Primitive //gamma∈actualSimpleFamily B R},
      annularWeight R j f (B.curves.length gamma.val):=by
     apply Finset.sum_congr rfl
     intro gamma _
     exact (annularWeight_pos R j f _ (B.curves.representative gamma.val).period_pos).symm
    _ = _:= (Finset.sum_subtype (actualSimpleFamily B R) (fun _=>Iff.rfl)
      (fun gamma=>annularWeight R j f (B.curves.length gamma))).symm
 · intro gamma hgamma
   have hR:R<B.curves.length gamma.val:=by
    apply lt_of_not_ge
    intro hh
    have hm:gamma.val∈actualSimpleFamily B R:=(mem_actualSimpleFamily B R _).mpr ⟨hh,gamma.property⟩
    exact hgamma (Finset.mem_map.mpr ⟨⟨gamma.val,hm⟩,Finset.mem_univ _,Subtype.ext rfl⟩)
   exact hyperbolic_fibres_cutoff _ (B.curves.representative gamma.val).period_pos R hR j hj (extendWindowTest f)

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)

include W0 Slices MI in
/-- Complete actual simple-waist first mean, uniform over EVERY original
unit-bounded Borel K_R^j test. Regime: g→∞, n/g→finite lam>0 only. -/
theorem actual_source_annular_mean_uniform
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,∀f:WindowTuple R j→ℝ,Measurable f→
 (∀t,|f t|≤1)→
 Integrable (fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
   ∑'gamma:SimpleCurve (A.model (gs m) (ns m) X),
    hyperbolicSignedFibre ((A.model (gs m) (ns m) X).curves.length gamma.val)
     ((A.model (gs m) (ns m) X).curves.representative gamma.val).period_pos R j (extendWindowTest f))
   (wpProbability G (gs m) (ns m)) ∧
 |(∫X:G.Moduli (gs m) (ns m) (fun _=>0),
    ∑'gamma:SimpleCurve (A.model (gs m) (ns m) X),
     hyperbolicSignedFibre ((A.model (gs m) (ns m) X).curves.length gamma.val)
      ((A.model (gs m) (ns m) X).curves.representative gamma.val).period_pos R j (extendWindowTest f)
   ∂wpProbability G (gs m) (ns m))/(gs m:ℝ)-
  (∫t in Icc 0 R,annularWeight R j f t*t*positivePlanarDensity P G lam t)|≤eps:=by
 obtain ⟨K,hK,hWeights⟩:=all_order_uniform_annular_weights R
 obtain ⟨Ng,hNg⟩:=actual_simple_signed_mean A hcA T MI W0 Slices
 obtain ⟨Nseq,hNseq⟩:=eventually_atTop.mp (hg.eventually_ge_atTop Ng)
 intro eps heps
 obtain ⟨N,hN⟩:=annular_simple_mean_uniform H T MI gs ns hg lam hlam hd R hR j hj eps heps
 refine ⟨max N Nseq,?_⟩
 intro m hm f hf hbound
 have hm1:N ≤ m:=(le_max_left N Nseq).trans hm
 have hm2:Nseq ≤ m:=(le_max_right N Nseq).trans hm
 obtain ⟨hw,_hp,hb⟩:=hWeights j hj f hf hbound
 have hs:=hNg (gs m) (hNseq m hm2) (ns m) R hR (annularWeight R j f) hw K (fun t _=>hb t)
 have he:(fun X:G.Moduli (gs m) (ns m) (fun _=>0)=>
   ∑'gamma:SimpleCurve (A.model (gs m) (ns m) X),
    hyperbolicSignedFibre ((A.model (gs m) (ns m) X).curves.length gamma.val)
     ((A.model (gs m) (ns m) X).curves.representative gamma.val).period_pos R j (extendWindowTest f))=
   (fun X=>actualSimpleSum (A.model (gs m) (ns m) X) R (annularWeight R j f)):=by
    funext X;exact source_annular_sum_eq _ R j hj f
 rw [he]
 exact ⟨hs.1,by rw [hs.2];exact hN m hm1 f hf hbound⟩

end WP.V5.AnnularMean
