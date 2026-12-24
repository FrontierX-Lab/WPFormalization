import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraFixedPoint
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open scoped Topology
variable {K : Set ℂ} [CompactSpace K]

/-- The original, unweighted native Borel Volterra map. -/
def nativeVolterraRhs (f : ℂ→ℂ) (p : ℂ) : ℂ := (p^2-1)⁻¹ *
  ((196/1875:ℂ)*p^3+p^2*(∫ t : ℝ in (0)..1, (t:ℂ)*f ((t:ℂ)*p))+
    (1/2:ℂ)*segmentConvolution f f p)

lemma exponentialLift_operator_eq (hK : Convex ℝ K) (h0 : (0:ℂ)∈K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) (b : ℝ) (u : C(K,ℂ)) (p : K) :
    exponentialLift b (weightedVolterraOperator hK h0 hden b u) p =
      nativeVolterraRhs (extendValue (exponentialLift b u)) p := by
  change (Real.exp (b*‖(p:ℂ)‖):ℂ)*
    ((Real.exp (-b*‖(p:ℂ)‖):ℂ)*((p:ℂ)^2-1)⁻¹ *
    ((196/1875:ℂ)*(p:ℂ)^3+(p:ℂ)^2*continuousLinearPrimitive hK h0 (exponentialLift b u) p+
      (1/2:ℂ)*(p:ℂ)*continuousConvolution hK h0 (exponentialLift b u) (exponentialLift b u) p))=_
  rw [continuousLinearPrimitive_apply_eq_extend, continuousConvolution_apply_eq_extend]
  have he : (Real.exp (b*‖(p:ℂ)‖):ℂ)*(Real.exp (-b*‖(p:ℂ)‖):ℂ)=1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    norm_num [neg_mul]
  unfold nativeVolterraRhs segmentConvolution
  calc
    _ = ((Real.exp (b*‖(p:ℂ)‖):ℂ)*(Real.exp (-b*‖(p:ℂ)‖):ℂ))*
      (((p:ℂ)^2-1)⁻¹ *((196/1875:ℂ)*(p:ℂ)^3+
        (p:ℂ)^2*(∫ t : ℝ in (0)..1, (t:ℂ)*extendValue (exponentialLift b u) ((t:ℂ)*(p:ℂ)))+
        (1/2:ℂ)*((p:ℂ)*(∫ t : ℝ in (0)..1,
          extendValue (exponentialLift b u) ((t:ℂ)*(p:ℂ))*
          extendValue (exponentialLift b u) ((1-(t:ℂ))*(p:ℂ)))))) := by ring
    _ = _ := by rw [he, one_mul]

lemma nativeVolterraRhs_analyticOnNhd (hK : Convex ℝ K) (h0 : (0:ℂ)∈interior K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) {f : ℂ→ℂ}
    (hf : ContinuousOn f K) (ha : AnalyticOnNhd ℂ f (interior K)) :
    AnalyticOnNhd ℂ (nativeVolterraRhs f) (interior K) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hlin := weightedSegmentPrimitive_analyticOnNhd hc hK h0 hf ha
  have hquad := segmentConvolution_analyticOnNhd hc hK h0 hf hf ha ha
  have hdena : AnalyticOnNhd ℂ (fun p : ℂ => (p^2-1)⁻¹) (interior K) := by
    intro p hp
    exact ((analyticAt_id.pow 2).sub analyticAt_const).inv (hden ⟨p, interior_subset hp⟩)
  exact hdena.mul (((analyticOnNhd_const.mul (analyticOnNhd_id.pow 3)).add hlin).add
    (analyticOnNhd_const.mul hquad))

lemma exponentialLift_operator_analyticOnNhd (hK : Convex ℝ K) (h0 : (0:ℂ)∈interior K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) (b : ℝ) (u : C(K,ℂ))
    (ha : AnalyticOnNhd ℂ (extendValue (exponentialLift b u)) (interior K)) :
    AnalyticOnNhd ℂ (extendValue (exponentialLift b
      (weightedVolterraOperator hK (interior_subset h0) hden b u))) (interior K) := by
  have hrhs := nativeVolterraRhs_analyticOnNhd hK h0 hden
    (extendValue_continuousOn (exponentialLift b u)) ha
  intro p hp
  apply (hrhs p hp).congr
  filter_upwards [isOpen_interior.mem_nhds hp] with z hz
  have hzk : z∈K := interior_subset hz
  simpa [extendValue, hzk] using
    (exponentialLift_operator_eq hK (interior_subset h0) hden b u ⟨z,hzk⟩).symm

lemma continuous_exponentialLift (b : ℝ) : Continuous (fun u : C(K,ℂ) => exponentialLift b u) := by
  let w : C(K,ℂ) := ⟨fun p => (Real.exp (b*‖(p:ℂ)‖):ℂ), by fun_prop⟩
  change Continuous (fun u : C(K,ℂ) => w*u)
  exact continuous_const.mul continuous_id

lemma extendValue_tendstoUniformlyOn {u : ℕ→C(K,ℂ)} {v : C(K,ℂ)}
    (h : Tendsto u atTop (𝓝 v)) : TendstoUniformlyOn (fun n => extendValue (u n))
      (extendValue v) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with n hn z hz
  have hbound := (v-u n).norm_coe_le_norm ⟨z,hz⟩
  have he : ‖v-u n‖=dist (u n) v := by rw [dist_eq_norm, norm_sub_rev]
  rw [he] at hbound
  have hzv : extendValue v z=v ⟨z,hz⟩ := extendValue_coe v ⟨z,hz⟩
  have hzu : extendValue (u n) z=u n ⟨z,hz⟩ := extendValue_coe (u n) ⟨z,hz⟩
  rw [hzv,hzu,dist_eq_norm]
  exact hbound.trans_lt hn

/-- Actual analytic solution on the interior of a compact convex set avoiding
±1, obtained from the constructed norm-convergent Picard sequence. -/
theorem exists_analytic_nativeVolterra_solution (hK : Convex ℝ K) (h0 : (0:ℂ)∈interior K)
    (hden : ∀ p : K, (p:ℂ)^2-1≠0) :
    ∃ f : ℂ→ℂ, ContinuousOn f K ∧ AnalyticOnNhd ℂ f (interior K) ∧
      ∀ p∈K, f p=nativeVolterraRhs f p := by
  obtain ⟨b,hb,u,hu,hlim⟩ := exists_weightedVolterra_fixedPoint hK (interior_subset h0) hden
  let T := weightedVolterraOperator hK (interior_subset h0) hden b
  have ha (n : ℕ) : AnalyticOnNhd ℂ
      (extendValue (exponentialLift b (T^[n] 0))) (interior K) := by
    induction n with
    | zero =>
      have he : extendValue (exponentialLift b (0:C(K,ℂ)))=(fun _ : ℂ => 0) := by
        funext z
        classical
        simp [extendValue, exponentialLift]
      simpa only [Function.iterate_zero_apply, he] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) (interior K))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact exponentialLift_operator_analyticOnNhd hK h0 hden b _ ih
  have hlift := (continuous_exponentialLift b).continuousAt.tendsto.comp hlim
  have hunif := (extendValue_tendstoUniformlyOn hlift).mono interior_subset
  have hdiff := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (fun n => (ha n).differentiableOn)) isOpen_interior
  refine ⟨extendValue (exponentialLift b u), extendValue_continuousOn _,
    hdiff.analyticOnNhd isOpen_interior, ?_⟩
  intro p hp
  have he := exponentialLift_operator_eq hK (interior_subset h0) hden b u ⟨p,hp⟩
  rw [hu] at he
  simpa [extendValue, hp] using he

end WP.Analysis.PainleveBorel
