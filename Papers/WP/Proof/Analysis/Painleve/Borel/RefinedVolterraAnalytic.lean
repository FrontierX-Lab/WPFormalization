import Papers.WP.Proof.Analysis.Painleve.Borel.RefinedVolterraFixedPoint
import Papers.WP.Proof.Analysis.Painleve.Borel.SlitBorelContinuation

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open scoped Topology
open WP.External.PainleveAnalytic
variable {K : Set ℂ} [CompactSpace K]

/-- An actual analytic solution with a uniform exponential bound determined
only by the product inverse bound B. -/
theorem exists_bounded_analytic_nativeVolterra_solution (hK : Convex ℝ K)
    (h0 : (0:ℂ)∈interior K) (hden : ∀ p : K, (p:ℂ)^2-1≠0)
    (B : ℝ) (hB : 0<B) (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B) :
    ∃ f : ℂ→ℂ, ContinuousOn f K ∧ AnalyticOnNhd ℂ f (interior K) ∧
      (∀ p∈K, f p=nativeVolterraRhs f p) ∧
      ∀ p∈K, ‖f p‖≤rayVolterraRadius B*Real.exp (rayVolterraWeight B*‖p‖) := by
  obtain ⟨u,huNorm,hu,hlim⟩ := exists_refinedVolterra_fixedPoint hK (interior_subset h0) hden B hB hBb
  let b := rayVolterraWeight B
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
    hdiff.analyticOnNhd isOpen_interior, ?_, ?_⟩
  · intro p hp
    have he := exponentialLift_operator_eq hK (interior_subset h0) hden b u ⟨p,hp⟩
    rw [hu] at he
    simpa [extendValue, hp] using he
  · intro p hp
    have hn := (exponentialLift_norm_le b u ⟨p,hp⟩).trans
      (mul_le_mul_of_nonneg_right huNorm (Real.exp_nonneg (b*‖p‖)))
    simpa [extendValue, hp] using hn

lemma nativeVolterra_solution_eq_slit_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) (h0 : (0:ℂ)∈U) (hsub : U⊆borelSlit) {f : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfe : ∀ z∈U, f z=nativeVolterraRhs f z) :
    EqOn f slitBorelH U := by
  have he := nativeVolterra_eqOn_intersection hU hU hcv hcv h0 h0 hf
    (slitBorelH_analytic.mono hsub) hfe (fun z hz => slitBorelH_nativeVolterra_equation (hsub hz))
  simpa only [inter_self] using he

lemma slitBorelH_bound_on_compact_convex (hK : Convex ℝ K) (h0 : (0:ℂ)∈interior K)
    (hsub : K⊆borelSlit) (B : ℝ) (hB : 0<B)
    (hBb : ∀ p : K, ‖(p:ℂ)‖*‖((p:ℂ)^2-1)⁻¹‖≤B)
    {p : ℂ} (hp : p∈interior K) :
    ‖slitBorelH p‖≤rayVolterraRadius B*Real.exp (rayVolterraWeight B*‖p‖) := by
  obtain ⟨f,hf,hfa,hfe,hfb⟩ := exists_bounded_analytic_nativeVolterra_solution hK h0
    (fun z => slit_denominator_ne_zero (hsub z.property)) B hB hBb
  have he := nativeVolterra_solution_eq_slit_on_convex isOpen_interior hK.interior h0
    (interior_subset.trans hsub) hfa (fun z hz => hfe z (interior_subset hz))
  rw [← he hp]
  exact hfb p (interior_subset hp)

end WP.Analysis.PainleveBorel
