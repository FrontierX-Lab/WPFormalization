import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.SquareTails
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Finite expectation bounds use identical marginal laws, never independence.
Their actual full-step application is supplied separately. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryMaximum

lemma maxAbs_square_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ) (m : ℕ) :
    Integrable (fun ω => (maxAbs m (fun i => X i ω))^2) μ := by
  have hi := integrable_finsetSum (Finset.range m) (fun i _ => h2 i)
  refine hi.mono' ((measurable_maxAbs X hX m).pow_const 2).aestronglyMeasurable ?_
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact maxAbs_square_le_sum m (fun i => X i ω))

lemma maxAbs_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ) (m : ℕ) :
    Integrable (fun ω => maxAbs m (fun i => X i ω)) μ :=
  ((memLp_two_iff_integrable_sq (measurable_maxAbs X hX m).aestronglyMeasurable).mpr
    (maxAbs_square_integrable μ X hX h2 m)).integrable (by norm_num)

lemma integral_tailSquare_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i)=μ.map (X 0)) (i : ℕ) (r : ℝ) :
    (∫ ω, tailSquare (X i ω) r ∂μ)=∫ ω, tailSquare (X 0 ω) r ∂μ := by
  have hm : Measurable (fun x : ℝ => tailSquare x r) := measurable_tailSquare id measurable_id r
  calc
    _ = ∫ x, tailSquare x r ∂μ.map (X i) := (integral_map (hX i).aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, tailSquare x r ∂μ.map (X 0) := by rw [hIdent i]
    _ = _ := integral_map (hX 0).aemeasurable hm.aestronglyMeasurable

/-- The source's finite maximum-square truncation estimate, for every real
threshold r>=0 and every finite m, using only common one-time marginals. -/
theorem maximum_square_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ)
    (hIdent : ∀ i, μ.map (X i)=μ.map (X 0)) (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (∫ ω, (maxAbs m (fun i => X i ω))^2 ∂μ) ≤
      r^2+(m : ℝ)*(∫ ω, tailSquare (X 0 ω) r ∂μ) := by
  have ht (i : ℕ) := integrable_tailSquare μ (X i) (hX i) (h2 i) r
  have hs := integrable_finsetSum (Finset.range m) (fun i _ => ht i)
  have hb := integral_mono (maxAbs_square_integrable μ X hX h2 m)
    ((integrable_const (r^2)).add hs) (fun ω => maxAbs_square_tail m (fun i => X i ω) r hr)
  calc
    _ ≤ ∫ ω, r^2+∑ i ∈ Finset.range m, tailSquare (X i ω) r ∂μ := hb
    _ = _ := by
      rw [integral_add (integrable_const (r^2)) hs,integral_const,probReal_univ,one_smul,
        integral_finsetSum (Finset.range m) (fun i _ => ht i)]
      simp only [integral_tailSquare_eq μ X hX hIdent,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Expected maximum square divided by N=n+1 vanishes from L2 alone. -/
theorem normalized_maximum_square_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ)
    (hIdent : ∀ i, μ.map (X i)=μ.map (X 0)) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ =>
      (∫ ω, (maxAbs ⌊((n+1 : ℕ) : ℝ)*T⌋₊ (fun i => X i ω))^2 ∂μ)/((n+1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := Real.sqrt (ε/2)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηsq : η^2=ε/2 := Real.sq_sqrt (by positivity)
  have hr : Tendsto (fun n : ℕ => η*Real.sqrt ((n+1 : ℕ) : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop hη
  have ht := square_tail_integral_tendsto_zero μ (X 0) (hX 0) (h2 0) _ hr
  have hupper : Tendsto (fun n : ℕ => η^2+T*(∫ ω, tailSquare (X 0 ω)
      (η*Real.sqrt ((n+1 : ℕ) : ℝ)) ∂μ)) atTop (𝓝 (η^2)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul ht)
  have he := hupper.eventually (gt_mem_nhds (show η^2 < ε by rw [hηsq];linarith))
  filter_upwards [he] with n hn
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let m : ℕ := ⌊N*T⌋₊
  let E : ℝ := ∫ ω, tailSquare (X 0 ω) (η*Real.sqrt N) ∂μ
  have hN : 0 < N := by dsimp [N];positivity
  have hE : 0 ≤ E := integral_nonneg (fun _ => tailSquare_nonneg _ _)
  have hm : (m : ℝ)/N ≤ T := (div_le_iff₀ hN).mpr
    (by simpa only [m,mul_comm] using (Nat.floor_le (mul_nonneg (le_of_lt hN) hT)))
  have hb := maximum_square_integral_bound μ X hX h2 hIdent m
    (η*Real.sqrt N) (mul_nonneg (le_of_lt hη) (Real.sqrt_nonneg _))
  have hB : (∫ ω, (maxAbs m (fun i => X i ω))^2 ∂μ)/N ≤ η^2+T*E := by
    calc
      _ ≤ ((η*Real.sqrt N)^2+(m : ℝ)*E)/N := (div_le_div_iff_of_pos_right hN).mpr hb
      _ = η^2+((m : ℝ)/N)*E := by
        rw [mul_pow,Real.sq_sqrt (le_of_lt hN)]
        field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hm hE]
  have hA : 0 ≤ (∫ ω, (maxAbs m (fun i => X i ω))^2 ∂μ)/N :=
    div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (le_of_lt hN)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hA]
  exact lt_of_le_of_lt hB hn

/-- Cauchy--Schwarz/Jensen converts the true square estimate to the expected
absolute maximum required by Whitt(i), still for every finite T>=0. -/
theorem normalized_maximum_mean_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (h2 : ∀ i, Integrable (fun ω => (X i ω)^2) μ)
    (hIdent : ∀ i, μ.map (X i)=μ.map (X 0)) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => ∫ ω,
      maxAbs ⌊((n+1 : ℕ) : ℝ)*T⌋₊ (fun i => X i ω)/Real.sqrt ((n+1 : ℕ) : ℝ) ∂μ)
        atTop (𝓝 0) := by
  simp_rw [integral_div]
  have hlim := (Real.continuous_sqrt.tendsto 0).comp
    (normalized_maximum_square_tendsto μ X hX h2 hIdent T hT)
  simp only [Real.sqrt_zero] at hlim
  apply squeeze_zero (fun n => div_nonneg
    (integral_nonneg (fun _ => maxAbs_nonneg _ _)) (Real.sqrt_nonneg _)) _ hlim
  intro n
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let m : ℕ := ⌊N*T⌋₊
  have hN : 0 < N := by dsimp [N];positivity
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^2) := (even_two : Even (2 : ℕ)).convexOn_pow
  have hJ := hc.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
    (ae_of_all _ (fun _ => mem_univ _))
    (maxAbs_integrable μ X hX h2 m) (maxAbs_square_integrable μ X hX h2 m)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,Real.sq_sqrt (le_of_lt hN)]
  exact (div_le_div_iff_of_pos_right hN).mpr hJ

end WP.V5.Brownian.BC.StationaryMaximum
