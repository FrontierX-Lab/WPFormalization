import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WhittFiniteDimensional
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WhittGridOscillation

/-! The discrete martingale functional CLT on the original Skorokhod space.
Fixed meshes converge by the finite-dimensional distributions. The
optional-bracket maximal estimate controls the difference to each mesh. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter SpineClassicalProposal
open scoped Topology NNReal ENNReal

local notation "Path" => SpineClassicalProposal.Path

/-- The original discrete martingale invariance principle, including zero variance. -/
theorem classical_whitt_discrete : WhittDiscreteTarget := by
  intro hFacts Ω hΩ μ hμ F D hM X hX hRead σ _ hMax hBracket ΩB hΩB ν hν B hB Z hZ hZRead
  letI : ∀ n, IsProbabilityMeasure (μ n) := hμ
  letI : IsProbabilityMeasure ν := hν
  letI : BorelSpace Path := hFacts.1
  obtain ⟨metric,hmetric,htop⟩ := classical_j1_literal_metric
  letI : MetricSpace Path := metric.replaceTopology htop.symm
  have hEd (x y : Path) : edist x y = j1EDist x y := congrFun (congrFun hmetric x) y
  let V (m : ℕ) (z : EuclideanSpace ℝ (Fin (m+2))) : Path :=
    uniformGridVectorPath m (WithLp.ofLp z)
  have hVcont (m : ℕ) : Continuous (V m) :=
    (continuous_uniformGridVectorPath m).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+2) => ℝ)).continuous
  have hGridMeas (m : ℕ) : Measurable (uniformGridPath m) :=
    (hVcont m).measurable.comp (measurable_path_finite_eval (gridTime m))
  obtain ⟨hJint,hJlim⟩ := hMax 1 one_pos
  have hV (t : ℝ) (ht : 0 < t) := (hBracket t ht).2
  have hGrid (m : ℕ) :
      WP.Probability.LawConverges μ (fun n ω => uniformGridPath m (X n ω))
        ν (fun ω => uniformGridPath m (Z ω)) := by
    apply (WP.Probability.lawConverges_iff_tendstoInDistribution μ _ ν _
      (fun n => (hGridMeas m).comp_aemeasurable (hX n))
      ((hGridMeas m).comp_aemeasurable hZ)).mpr
    have hFinite := whitt_discrete_finite_dimensional μ F D hM X hX hRead σ hJint hJlim hV
      ν B hB Z hZ hZRead (gridTime m)
    exact TendstoInDistribution.continuous_comp (g := V m) (hVcont m) hFinite
  apply (WP.Probability.lawConverges_iff_tendstoInDistribution μ X ν Z hX hZ).mpr
  refine ⟨hX,hZ,?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  let fbc : BoundedContinuousFunction Path ℝ :=
    { toFun := f
      continuous_toFun := hL.continuous
      map_bounded' := ⟨C,hC⟩ }
  have hInt {S : Type} [MeasurableSpace S] {p : Measure S} [IsProbabilityMeasure p]
      {A : S → Path} (hA : AEMeasurable A p) : Integrable (fun ω => f (A ω)) p :=
    Integrable.of_bound (hL.continuous.measurable.comp_aemeasurable hA).aestronglyMeasurable
      ‖fbc‖ (Eventually.of_forall fun _ => fbc.norm_coe_le_norm _)
  simp only [ProbabilityMeasure.coe_mk]
  simp_rw [integral_map (hX _) hL.continuous.aestronglyMeasurable,
    integral_map hZ hL.continuous.aestronglyMeasurable]
  have hRight : Tendsto (fun m => ∫ ω,f (uniformGridPath m (Z ω)) ∂ν) atTop
      (𝓝 (∫ ω,f (Z ω) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖fbc‖)
    · intro m
      exact (fbc.continuous.measurable.comp_aemeasurable
        ((hGridMeas m).comp_aemeasurable hZ)).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      exact Eventually.of_forall (fun _ => fbc.norm_coe_le_norm _)
    · exact Eventually.of_forall (fun ω => hL.continuous.continuousAt.tendsto.comp
        (tendsto_uniformGridPath (Z ω)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C' := max 0 C
  let a := (ε/6)/((L:ℝ)+1)
  let q := (ε/6)/(C'+1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 < q := by dsimp [q,C']; positivity
  have hC' : 0 ≤ C' := le_max_left _ _
  have hLa : (L:ℝ)*a ≤ ε/6 := by
    dsimp only [a]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (L:ℝ)+1)]
    nlinarith only [hε]
  have hCq : C'*q ≤ ε/6 := by
    dsimp only [q]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < C'+1)]
    nlinarith only [hε]
  have hGridOsc := whitt_grid_oscillation μ F D hM σ hJint hJlim hV a q ha hq
  obtain ⟨m,hm,hRightm⟩ := (hGridOsc.and ((Metric.tendsto_nhds.mp hRight) (ε/3)
    (by positivity))).exists
  have hMid := (Metric.tendsto_nhds.mp (hGrid m fbc)) (ε/3) (by positivity)
  filter_upwards [hm,hMid] with n hn hMidn
  have hMrow : ∀ n k, Measurable (scaledWhittRow (D n) n k) := fun n k =>
    (((martingale_scaledWhittRow (D n) n (hM n)).stronglyMeasurable k).mono ((F n).le k)).measurable
  let S := gridRowOscillationEvent (fun n => scaledWhittRow (D n) n) m n a
  have hS : MeasurableSet S := measurableSet_gridRowOscillationEvent _ hMrow m n a
  have hBound (ω : Ω n) : |f (X n ω)-f (uniformGridPath m (X n ω))| ≤ C' :=
    (by simpa only [Real.dist_eq] using hC (X n ω) (uniformGridPath m (X n ω)) :
      |f (X n ω)-f (uniformGridPath m (X n ω))| ≤ C).trans (le_max_right _ _)
  have hSmall (ω : Ω n) (hω : ω ∉ S) :
      |f (X n ω)-f (uniformGridPath m (X n ω))| ≤ (L:ℝ)*a := by
    have he := whitt_grid_error_le D X hRead m n a ha.le ω hω
    rw [← hEd,edist_dist,ENNReal.ofReal_le_ofReal_iff ha.le] at he
    simpa only [Real.dist_eq] using hL.dist_le_mul_of_le he
  have hIntGrid : Integrable (fun ω => f (uniformGridPath m (X n ω))) (μ n) :=
    hInt ((hGridMeas m).comp_aemeasurable (hX n))
  have hLeft := WP.Probability.integral_abs_le_of_small_exception (μ n)
    (fun ω => f (X n ω)-f (uniformGridPath m (X n ω))) ((hInt (hX n)).sub hIntGrid)
    S hS.nullMeasurableSet C' ((L:ℝ)*a) (by positivity) hBound hSmall
  rw [integral_sub (hInt (hX n)) hIntGrid] at hLeft
  have hLeft' : dist (∫ ω,f (X n ω) ∂μ n) (∫ ω,f (uniformGridPath m (X n ω)) ∂μ n) ≤ ε/3 := by
    rw [Real.dist_eq]
    have hTail := (mul_le_mul_of_nonneg_left hn.le hC').trans hCq
    change (μ n).real S < q at hn
    linarith only [hLeft,hLa,hTail]
  change dist (∫ ω,f (uniformGridPath m (X n ω)) ∂μ n)
    (∫ ω,f (uniformGridPath m (Z ω)) ∂ν) < ε/3 at hMidn
  exact (dist_triangle4 _ (∫ ω,f (uniformGridPath m (X n ω)) ∂μ n)
    (∫ ω,f (uniformGridPath m (Z ω)) ∂ν) _).trans_lt
      (by linarith only [hLeft',hMidn,hRightm])

end WP.Probability.SpineClassical
