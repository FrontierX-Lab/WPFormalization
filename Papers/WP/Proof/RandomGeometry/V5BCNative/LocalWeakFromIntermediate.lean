import Papers.WP.Proof.Geometry.ProperClosedBallBorel
import Papers.WP.Proof.Local.QuotientClassBorel.Restriction
import Papers.WP.Proof.Local.FiniteFactorial.EventTV
import Papers.WP.Proof.Probability.V5ExpectedDistanceStability.WeakStability

/-! The two limit passages in §21.1. The intermediate family may depend
on the accuracy parameter. Its limiting law is used only after the
prelimit has converged for that fixed parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace WP.V5.MeasuredGeometry

open CompactProper CompactGlobal WP.V5.Local.Statements WP.V5.Local.QuotientClassBorel
open WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof

private theorem integral_gap_le_oscillation_mul_tv
    {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (G : E → ℝ) (hG : Measurable G)
    (a b : ℝ) (hab : a ≤ b) (hBounds : ∀ x, a ≤ G x ∧ G x ≤ b) :
    |(∫ x, G x ∂μ) - ∫ x, G x ∂ν| ≤ (b - a) * totalVariationDistance μ ν := by
  let c := (a + b) / 2
  let F (x : E) := G x - c
  have hF : Measurable F := hG.sub measurable_const
  have hBound (x : E) : |F x| ≤ (b-a)/2 := by
    obtain ⟨hx₁,hx₂⟩ := hBounds x
    dsimp [F,c]
    rw [abs_le]
    constructor <;> linarith
  have hInt (m : Measure E) [IsProbabilityMeasure m] :
      (∫ x, G x ∂m) = (∫ x, F x ∂m) + c := by
    have hI : Integrable F m :=
      Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable _
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hBound x)
    calc
      (∫ x, G x ∂m) = ∫ x, F x + c ∂m := by simp [F]
      _ = (∫ x, F x ∂m) + c := by
        rw [integral_add hI (integrable_const c)]
        simp
  rw [hInt μ,hInt ν,add_sub_add_right_eq_sub]
  convert abs_integral_sub_le_two_mul_tv μ ν F hF ((b-a)/2) (by linarith) hBound using 1; ring

/-- Quantitative comparison of a compact test at one fixed intermediate law.
Centering the test on its range gives the oscillation factor. -/
theorem probabilityMeasure_test_limsup_le_of_intermediate_tv
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ M : ℕ → ProbabilityMeasure E) (N ν : ProbabilityMeasure E) (δ η : ℝ)
    (hM : Tendsto M atTop (𝓝 N))
    (hμ : ∀ ε, 0 < ε → ∀ᶠ n in atTop,
      totalVariationDistance (μ n).toMeasure (M n).toMeasure ≤ δ + ε)
    (hν : totalVariationDistance N.toMeasure ν.toMeasure ≤ η)
    (G : BoundedContinuousFunction E ℝ) (a b : ℝ) (hab : a ≤ b)
    (hBounds : ∀ x, a ≤ G x ∧ G x ≤ b) :
    Filter.limsup (fun n => |(∫ x, G x ∂(μ n).toMeasure) - ∫ x, G x ∂ν.toMeasure|)
      atTop ≤ (b-a) * (δ + η) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (fun _ => abs_nonneg _))
  let ζ := ε / (2 * (1 + (b-a)))
  have hζ : 0 < ζ := div_pos hε (by linarith)
  have hζe : ζ * (2 * (1 + (b-a))) = ε :=
    div_mul_cancel₀ _ (by linarith)
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hM) G
  filter_upwards [hμ ζ hζ,(Metric.tendsto_nhds.mp hTest) (ε/2) (by positivity)] with n hn hClose
  let A := ∫ x, G x ∂(μ n).toMeasure
  let B := ∫ x, G x ∂(M n).toMeasure
  let C := ∫ x, G x ∂N.toMeasure
  let D := ∫ x, G x ∂ν.toMeasure
  have hAB : |A - B| ≤ (b-a) * (δ + ζ) :=
    (integral_gap_le_oscillation_mul_tv _ _ G G.continuous.measurable a b hab hBounds).trans
      (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hab))
  have hCD : |C - D| ≤ (b-a) * η :=
    (integral_gap_le_oscillation_mul_tv _ _ G G.continuous.measurable a b hab hBounds).trans
      (mul_le_mul_of_nonneg_left hν (sub_nonneg.mpr hab))
  have hBC : |B - C| < ε/2 := by simpa only [Real.dist_eq] using hClose
  have hTri := (abs_sub_le A C D).trans (add_le_add (abs_sub_le A B C) le_rfl)
  change |A - D| ≤ (b-a) * (δ + η) + ε
  linarith only [hAB,hCD,hBC,hTri,hζe,hζ]

/-- Weak convergence through a fixed intermediate law and vanishing total
variation errors on both sides. The two limits are taken in that order. -/
theorem probabilityMeasure_tendsto_of_intermediate_tv
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (M : ℕ → ℕ → ProbabilityMeasure E) (N : ℕ → ProbabilityMeasure E)
    (δ η : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hM : ∀ j, Tendsto (M j) atTop (𝓝 (N j)))
    (hμ : ∀ j ε, 0 < ε → ∀ᶠ n in atTop,
      totalVariationDistance (μ n).toMeasure (M j n).toMeasure ≤ δ j + ε)
    (hν : ∀ j, totalVariationDistance (N j).toMeasure ν.toMeasure ≤ η j) :
    Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro G
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B : ℝ := 2 * ‖G‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ζ := ε / (4 * (1 + B))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζe : ζ * (4 * (1 + B)) = ε := by
    dsimp [ζ]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨j,hδj,hηj⟩ :=
    ((hδ.eventually (Iio_mem_nhds hζ)).and (hη.eventually (Iio_mem_nhds hζ))).exists
  have hC := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hM j)) G
  have hC' := (Metric.tendsto_nhds.mp hC) ζ hζ
  filter_upwards [hμ j ζ hζ,hC'] with n hn hCn
  let A := ∫ x, G x ∂(μ n).toMeasure
  let b := ∫ x, G x ∂(M j n).toMeasure
  let c := ∫ x, G x ∂(N j).toMeasure
  let d := ∫ x, G x ∂ν.toMeasure
  have hTest (x : E) : |G x| ≤ ‖G‖ := by
    simpa only [Real.norm_eq_abs] using G.norm_coe_le_norm x
  have hab : |A - b| ≤ B * (δ j + ζ) :=
    (abs_integral_sub_le_two_mul_tv _ _ G G.continuous.measurable ‖G‖ (norm_nonneg _) hTest).trans
      (mul_le_mul_of_nonneg_left hn hB)
  have hcd : |c - d| ≤ B * η j :=
    (abs_integral_sub_le_two_mul_tv _ _ G G.continuous.measurable ‖G‖ (norm_nonneg _) hTest).trans
      (mul_le_mul_of_nonneg_left (hν j) hB)
  have hbc : |b - c| < ζ := by simpa only [Real.dist_eq] using hCn
  change dist A d < ε
  rw [Real.dist_eq]
  calc
    |A-d| ≤ |A-b| + |b-c| + |c-d| := (abs_sub_le A c d).trans
      (add_le_add (abs_sub_le A b c) le_rfl)
    _ ≤ B * (δ j + ζ) + |b-c| + B * η j := add_le_add (add_le_add hab le_rfl) hcd
    _ < ε := by
      have hd := mul_le_mul_of_nonneg_left (le_of_lt hδj) hB
      have ht := mul_le_mul_of_nonneg_left (le_of_lt hηj) hB
      have hp := mul_nonneg hB hζ.le
      linarith only [hζe,hd,ht,hp,hbc,hζ]

private theorem localGHP_ball_tail (q : ProperGHP) (r : ℝ≥0) :
    localGHPDistance q (compactToProperClass (measuredBall q r)) ≤ Real.exp (-(r : ℝ)) := by
  refine Quot.inductionOn q ?_
  intro X
  change localGHPDistance (toProperGHP X) (compactToProperClass (measuredBall (toProperGHP X) r)) ≤ _
  rw [measuredBall_mk_proved]
  change localGHPDistance (toProperGHP X) (compactToProperClass (toCompactGHP (X.closedBall r))) ≤ _
  rw [compactToProperClass_mk]
  exact (ProperZero.properGHP_representative_inf_eq X (X.closedBall r).toProper).trans_le
    (ProperTruncation.localGHP_ball_truncation_proved X r).1

private theorem proper_test_truncation_bound
    (p : ProbabilityMeasure ProperGHP) (R : ℝ≥0)
    (G : BoundedContinuousFunction ProperGHP ℝ) (L : ℝ≥0)
    (hLip : let _ : MetricSpace ProperGHP := properClassMetric; LipschitzWith L G) :
    |(∫ q, G (compactToProperClass (measuredBall q R)) ∂p.toMeasure) -
      ∫ q, G q ∂p.toMeasure| ≤ (L : ℝ) * Real.exp (-(R : ℝ)) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  let T (q : ProperGHP) := compactToProperClass (measuredBall q R)
  have hT : Measurable T := measurable_compactToProperClass.comp (measurable_properClosedBall R)
  have h := WP.Probability.ExpectedDistanceStability.integral_lipschitz_difference_bound
    p.toMeasure id T measurable_id.aemeasurable hT.aemeasurable
    (fun _ => Real.exp (-(R : ℝ))) (integrable_const _)
    (fun q => localGHP_ball_tail q R) G G.map_bounded' L hLip
  simpa only [id_eq,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h

/-- The two whole-space truncations contribute at most two exponential
tails to a bounded one-Lipschitz local test at radius R. -/
theorem proper_test_limsup_le_two_exp_of_measured_ball_law
    (μ : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure ProperGHP) (R : ℝ≥0)
    (hBall : Tendsto (fun n => (μ n).map (fun q => measuredBall q R)) atTop
      (𝓝 (ν.map (fun q => measuredBall q R))))
    (G : BoundedContinuousFunction ProperGHP ℝ)
    (hLip : let _ : MetricSpace ProperGHP := properClassMetric; LipschitzWith 1 G) :
    Filter.limsup (fun n => |(∫ q, G q ∂(μ n).toMeasure) - ∫ q, G q ∂ν.toMeasure|) atTop ≤
      2 * Real.exp (-(R : ℝ)) := by
  let B (q : ProperGHP) := measuredBall q R
  let T (q : ProperGHP) := compactToProperClass (B q)
  have hB : Measurable B := measurable_properClosedBall R
  let F : BoundedContinuousFunction CompactGHP ℝ :=
    G.compContinuous ⟨compactToProperClass,continuous_compactToProperClass⟩
  have hEval (p : ProbabilityMeasure ProperGHP) :
      (∫ q, F q ∂(p.map B).toMeasure) = ∫ q, G (T q) ∂p.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hB.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hBall) F
  apply le_of_forall_pos_le_add
  intro ε hε
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (fun _ => abs_nonneg _))
  filter_upwards [(Metric.tendsto_nhds.mp hTest) ε hε] with n hn
  rw [Real.dist_eq,hEval,hEval] at hn
  let A := ∫ q, G q ∂(μ n).toMeasure
  let B' := ∫ q, G (T q) ∂(μ n).toMeasure
  let C := ∫ q, G (T q) ∂ν.toMeasure
  let D := ∫ q, G q ∂ν.toMeasure
  have hAB : |A-B'| ≤ Real.exp (-(R : ℝ)) := by
    rw [abs_sub_comm]
    simpa using proper_test_truncation_bound (μ n) R G 1 hLip
  have hCD : |C-D| ≤ Real.exp (-(R : ℝ)) := by
    simpa using proper_test_truncation_bound ν R G 1 hLip
  have hBC : |B'-C| < ε := hn
  have hTri := (abs_sub_le A C D).trans (add_le_add (abs_sub_le A B' C) le_rfl)
  change |A-D| ≤ 2 * Real.exp (-(R : ℝ)) + ε
  linarith only [hAB,hCD,hBC,hTri]

/-- At a fixed physical observation radius, only the two exact exponential
truncation errors remain after the measured ball laws converge. -/
theorem proper_test_limsup_gap_of_measured_ball_law
    (μ : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure ProperGHP) (r : ℝ≥0)
    (G : BoundedContinuousFunction ProperGHP ℝ)
    (hLip : ∀ x y, |G x - G y| ≤ localGHPDistance x y)
    (hBall : Tendsto (fun n => (μ n).map (fun q => measuredBall q r)) atTop
      (𝓝 (ν.map (fun q => measuredBall q r)))) :
    Filter.limsup (fun n => |(∫ q, G q ∂(μ n).toMeasure) - ∫ q, G q ∂ν.toMeasure|) atTop ≤
      2 * Real.exp (-(r : ℝ)) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  have hOne : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    exact hLip x y
  exact proper_test_limsup_le_two_exp_of_measured_ball_law μ ν r hBall G hOne

/-- The exponential tail of the original local distance upgrades
weak convergence at each positive integer radius to the whole proper
law. No length hypothesis is needed on the sampled metric spaces. -/
theorem proper_law_tendsto_of_measured_ball_laws
    (μ : ℕ → ProbabilityMeasure ProperGHP) (ν : ProbabilityMeasure ProperGHP)
    (hBall : ∀ r : ℕ, 0 < r → Tendsto
      (fun n => (μ n).map (fun q => measuredBall q (r : ℝ≥0))) atTop
      (𝓝 (ν.map (fun q => measuredBall q (r : ℝ≥0))))) :
    Tendsto μ atTop (𝓝 ν) := by
  let _ : MetricSpace ProperGHP := properClassMetric
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro G hBound ⟨L,hLip⟩
  let gb : BoundedContinuousFunction ProperGHP ℝ := ⟨⟨G,hLip.continuous⟩,hBound⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hExp : Tendsto (fun r : ℕ => (L : ℝ) * Real.exp (-((r+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    simpa only [mul_zero,Function.comp_def] using he.const_mul (L : ℝ)
  obtain ⟨j,hj⟩ := (hExp.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  let r := j+1
  let B (q : ProperGHP) := measuredBall q (r : ℝ≥0)
  let T (q : ProperGHP) := compactToProperClass (B q)
  have hB : Measurable B := measurable_properClosedBall _
  let F : BoundedContinuousFunction CompactGHP ℝ := gb.compContinuous ⟨compactToProperClass,continuous_compactToProperClass⟩
  have hTest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hBall r (Nat.succ_pos j))) F
  have hTrunc (p : ProbabilityMeasure ProperGHP) :
      |(∫ q, G (T q) ∂p.toMeasure) - ∫ q, G q ∂p.toMeasure| ≤
        (L : ℝ) * Real.exp (-(r : ℝ)) := by
    simpa [NNReal.coe_natCast,gb,T,B] using proper_test_truncation_bound p (r : ℝ≥0) gb L hLip
  have hEval (p : ProbabilityMeasure ProperGHP) :
      (∫ q, F q ∂(p.map B).toMeasure) = ∫ q, G (T q) ∂p.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map hB.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  have hClose := (Metric.tendsto_nhds.mp hTest) (ε/2) (by positivity)
  filter_upwards [hClose] with n hn
  change dist (∫ q, G q ∂(μ n).toMeasure) (∫ q, G q ∂ν.toMeasure) < ε
  rw [Real.dist_eq, hEval, hEval] at hn
  rw [Real.dist_eq]
  let a := ∫ q, G q ∂(μ n).toMeasure
  let b := ∫ q, G (T q) ∂(μ n).toMeasure
  let c := ∫ q, G (T q) ∂ν.toMeasure
  let d := ∫ q, G q ∂ν.toMeasure
  change |a - d| < ε
  have hab : |a-b| < ε/4 := (abs_sub_comm a b) ▸ (hTrunc (μ n)).trans_lt hj
  have hcd : |c-d| < ε/4 := (hTrunc ν).trans_lt hj
  have hbc : |b-c| < ε/2 := hn
  have htri := (abs_sub_le a c d).trans (add_le_add (abs_sub_le a b c) le_rfl)
  linarith only [hab,hcd,hbc,htri]

end WP.V5.MeasuredGeometry
