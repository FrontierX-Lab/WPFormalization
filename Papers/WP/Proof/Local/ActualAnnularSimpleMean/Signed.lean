import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Nonnegative
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Assembly

/-! Genuine signed integrability and SAME-measure mean identification.
Both positive parts are finite before taking any Bochner difference. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.SimpleFirstMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 (T:MulticurveTopology.{u,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 {g n:ℕ}

lemma actualSimpleSum_ofReal (B:BorderedGeometry.{u,v})(W:ℝ)(q:ℝ→ℝ)(hq:∀t,0≤q t):
 actualSimpleSum B W (fun t=>ENNReal.ofReal (q t))=ENNReal.ofReal (actualSimpleSum B W q):=by
 unfold actualSimpleSum
 exact (ENNReal.ofReal_sum_of_nonneg (fun t _=>hq (B.curves.length t))).symm
lemma oldSimpleSum_ofReal (X:G.Moduli g n (fun _=>0))(W:ℝ)(q:ℝ→ℝ)(hq:∀t,0≤q t):
 simpleSum H X W (fun t=>ENNReal.ofReal (q t))=ENNReal.ofReal (simpleSum H X W q):=by
 unfold simpleSum
 exact (ENNReal.ofReal_sum_of_nonneg (fun t _=>hq (H.length t))).symm

include W0 Slices MI in
lemma actual_nonnegative_simple_mean (hg:WP.Stable g n)
 (h11:(g,n)≠(1,1))(h20:(g,n)≠(2,0))(W:ℝ)(q:ℝ→ℝ)(hq:Measurable q)(hq0:∀t,0≤q t)
 (hint:Integrable (fun X:G.Moduli g n (fun _=>0)=>simpleSum H X W q) (wpProbability G g n)):
 Integrable (fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) W q) (wpProbability G g n) ∧
 (∫X,actualSimpleSum (A.model g n X) W q ∂wpProbability G g n)=
 (∫X,simpleSum H X W q ∂wpProbability G g n):=by
 have hm:=(actual_simple_nn_integral A hcA T MI W0 Slices hg h11 h20 W
  (fun t=>ENNReal.ofReal (q t)) (ENNReal.measurable_ofReal.comp hq)).1
 have hm':Measurable (fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) W q):=by
  have hh:=hm.ennreal_toReal
  have he:(fun X:G.Moduli g n (fun _=>0)=>(actualSimpleSum (A.model g n X) W (fun t=>ENNReal.ofReal (q t))).toReal)=
   (fun X=>actualSimpleSum (A.model g n X) W q):=by
    funext X
    rw [actualSimpleSum_ofReal _ W q hq0,ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg (fun t _=>hq0 _)
  rwa [he] at hh
 have hA:∀X:G.Moduli g n (fun _=>0),0≤actualSimpleSum (A.model g n X) W q:=
  fun X=>Finset.sum_nonneg (fun t _=>hq0 _)
 have hO:∀X:G.Moduli g n (fun _=>0),0 ≤ simpleSum H X W q:=
  fun X=>Finset.sum_nonneg (fun t _=>hq0 _)
 have he:=actual_simple_nn_probability_integral A hcA T MI W0 Slices hg h11 h20 W
  (fun t=>ENNReal.ofReal (q t)) (ENNReal.measurable_ofReal.comp hq)
 simp only [actualSimpleSum_ofReal _ W q hq0,oldSimpleSum_ofReal (H:=H) _ W q hq0] at he
 refine ⟨?_,?_⟩
 · apply (lintegral_ofReal_ne_top_iff_integrable hm'.aestronglyMeasurable (Filter.Eventually.of_forall hA)).mp
   rw [he]
   exact (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable (Filter.Eventually.of_forall hO)).mpr hint
 · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hA) hm'.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hO) hint.aestronglyMeasurable,he]

include W0 Slices MI in
/-- One genus threshold precedes every n, physical cutoff and bounded Borel
signed test. Actual source integrability is established, not defaulted. -/
theorem actual_simple_signed_mean:
 ∃N:ℕ,∀g≥N,∀n:ℕ,∀W:ℝ,0≤W→∀q:ℝ→ℝ,Measurable q→∀C:ℝ,
 (∀t∈Icc (0:ℝ) W,|q t|≤C)→
 Integrable (fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) W q) (wpProbability G g n) ∧
 (∫X,actualSimpleSum (A.model g n X) W q ∂wpProbability G g n)=
 (∫X,simpleSum H X W q ∂wpProbability G g n):=by
 obtain ⟨N,hN⟩:=simpleSum_integrable_and_mean H T MI
 refine ⟨max N 3,?_⟩
 intro g hg n W hW q hq C hC
 have hg3:3≤g:=(le_max_right N 3).trans hg
 have hn:N≤g:=(le_max_left N 3).trans hg
 have hs:WP.Stable g n:=by unfold WP.Stable;omega
 have h11:(g,n)≠(1,1):=by intro h;have:=congrArg Prod.fst h;omega
 have h20:(g,n)≠(2,0):=by intro h;have:=congrArg Prod.fst h;omega
 let qp:ℝ→ℝ:=fun t=>max (q t) 0
 let qn:ℝ→ℝ:=fun t=>max (-q t) 0
 have hqp:Measurable qp:=hq.max measurable_const
 have hqn:Measurable qn:=hq.neg.max measurable_const
 have hp0:∀t,0≤qp t:=fun _=>le_max_right _ _
 have hn0:∀t,0≤qn t:=fun _=>le_max_right _ _
 have hpb:∀t∈Icc (0:ℝ) W,|qp t|≤C:=by
  intro t ht;rw [abs_of_nonneg (hp0 t)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hC t ht)
 have hnb:∀t∈Icc (0:ℝ) W,|qn t|≤C:=by
  intro t ht;rw [abs_of_nonneg (hn0 t)]
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (hC t ht)
 have hp:=actual_nonnegative_simple_mean A hcA T MI W0 Slices hs h11 h20 W qp hqp hp0
  (hN g hn n W hW qp hqp C hpb).1
 have hn':=actual_nonnegative_simple_mean A hcA T MI W0 Slices hs h11 h20 W qn hqn hn0
  (hN g hn n W hW qn hqn C hnb).1
 have hdiff (B:BorderedGeometry.{u,w}):actualSimpleSum B W q=actualSimpleSum B W qp-actualSimpleSum B W qn:=by
  unfold actualSimpleSum;rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _=>(WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm)
 have hold (X:G.Moduli g n (fun _=>0)):simpleSum H X W q=simpleSum H X W qp-simpleSum H X W qn:=by
  unfold simpleSum;rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _=>(WP.V5.Stage1.PositivePlanar.Weighted.positive_negative_identity _).symm)
 have heA:(fun X:G.Moduli g n (fun _=>0)=>actualSimpleSum (A.model g n X) W q)=
  fun X=>actualSimpleSum (A.model g n X) W qp-actualSimpleSum (A.model g n X) W qn:=funext fun X=>hdiff _
 have heO:(fun X:G.Moduli g n (fun _=>0)=>simpleSum H X W q)=
  fun X=>simpleSum H X W qp-simpleSum H X W qn:=funext hold
 refine ⟨heA ▸ hp.1.sub hn'.1,?_⟩
 rw [heA,heO,integral_sub hp.1 hn'.1,
  integral_sub (hN g hn n W hW qp hqp C hpb).1 (hN g hn n W hW qn hqn C hnb).1,hp.2,hn'.2]

end WP.V5.AnnularMean
