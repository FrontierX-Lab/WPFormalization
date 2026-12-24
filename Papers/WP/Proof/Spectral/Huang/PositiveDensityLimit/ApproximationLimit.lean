import Mathlib

/-! The paper's g-FIRST,Q-SECOND limit argument on varying probability
spaces. Approximate constants become Cauchy; no limit/positivity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace WP.V5.Spectral.PositiveDensityLimit
open MeasureTheory Set Real Filter
open scoped _root_.Topology

variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]

lemma integral_constant_distance_le (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (i : ℕ) [IsProbabilityMeasure (mu i)] (hZ : Integrable (Z i) (mu i)) (a b : ℝ) :
    |a-b| ≤ (∫ x,|Z i x-a| ∂mu i)+(∫ x,|Z i x-b| ∂mu i) := by
  calc
    _ = ∫ _x : X i, |a-b| ∂mu i := by simp only [integral_const,probReal_univ,one_smul]
    _ ≤ ∫ x : X i, |Z i x-a|+|Z i x-b| ∂mu i := by
      apply integral_mono (integrable_const _) ((hZ.sub (integrable_const a)).abs.add (hZ.sub (integrable_const b)).abs)
      intro x
      simpa only [Pi.add_apply, Pi.sub_apply, abs_sub_comm (Z i x) a] using abs_sub_le a (Z i x) b
    _ = _ := integral_add (hZ.sub (integrable_const a)).abs (hZ.sub (integrable_const b)).abs

/-- No all-index stability/probability premise: arbitrary finite prefixes
are permitted, as in the original WP sequence statement. -/
theorem constants_cauchy_and_L1_limit
    (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i : ℕ in atTop, IsProbabilityMeasure (mu i))
    (value error : ℕ → ℝ) (herror : Tendsto error atTop (𝓝 0))
    (happrox : ∀ Q : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i : ℕ in atTop,
      Integrable (Z i) (mu i) ∧ (∫ x, |Z i x-value Q| ∂mu i) ≤ error Q+eta) :
    CauchySeq value ∧ ∃ m : ℝ, Tendsto value atTop (𝓝 m) ∧
      (∀ᶠ i : ℕ in atTop, Integrable (Z i) (mu i)) ∧
      Tendsto (fun i => ∫ x, |Z i x-m| ∂mu i) atTop (𝓝 0) := by
  have hc : CauchySeq value := by
    apply Metric.cauchySeq_iff.mpr
    intro eta heta
    obtain ⟨Q0,hQ0⟩ := eventually_atTop.mp ((tendsto_order.mp herror).2 (eta/8) (by linarith))
    refine ⟨Q0,?_⟩
    intro Q hQ R hR
    obtain ⟨i,hpi,hQi,hRi⟩ := (hprob.and ((happrox Q (eta/8) (by linarith)).and
      (happrox R (eta/8) (by linarith)))).exists
    let : IsProbabilityMeasure (mu i) := hpi
    have hb := integral_constant_distance_le mu Z i hQi.1 (value Q) (value R)
    rw [Real.dist_eq]
    linarith [hQ0 Q hQ,hQ0 R hR,hQi.2,hRi.2]
  obtain ⟨m,hm⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨hc,m,hm,(happrox 0 1 zero_lt_one).mono (fun i hi => hi.1),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro eta heta
  have hev := (tendsto_order.mp herror).2 (eta/4) (by linarith)
  have hmv : ∀ᶠ Q : ℕ in atTop, |value Q-m| < eta/4 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hm) (eta/4) (by linarith)
  obtain ⟨Q,hQe,hQm⟩ := (hev.and hmv).exists
  filter_upwards [hprob,happrox Q (eta/4) (by linarith)] with i hpi hi
  let : IsProbabilityMeasure (mu i) := hpi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hb : (∫ x,|Z i x-m| ∂mu i) ≤ (∫ x,|Z i x-value Q| ∂mu i)+|value Q-m| := by
    calc
      _ ≤ ∫ x : X i,|Z i x-value Q|+|value Q-m| ∂mu i := by
        apply integral_mono (hi.1.sub (integrable_const m)).abs
          ((hi.1.sub (integrable_const (value Q))).abs.add (integrable_const _))
        intro x
        exact abs_sub_le (Z i x) (value Q) m
      _ = _ := by
        have h1 : Integrable (fun x => |Z i x-value Q|) (mu i) := (hi.1.sub (integrable_const (value Q))).abs
        rw [integral_add h1 (integrable_const _)]
        simp only [integral_const,probReal_univ,one_smul]
  linarith [hi.2]

lemma L1_constant_unique (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i : ℕ in atTop, IsProbabilityMeasure (mu i))
    (hZ : ∀ᶠ i : ℕ in atTop, Integrable (Z i) (mu i))
    (a b : ℝ)
    (ha : Tendsto (fun i => ∫ x, |Z i x-a| ∂mu i) atTop (𝓝 0))
    (hb : Tendsto (fun i => ∫ x, |Z i x-b| ∂mu i) atTop (𝓝 0)) : a=b := by
  have hbound : ∀ᶠ i : ℕ in atTop, |a-b| ≤
      (∫ x, |Z i x-a| ∂mu i)+(∫ x, |Z i x-b| ∂mu i) := by
    filter_upwards [hprob,hZ] with i hpi hi
    let : IsProbabilityMeasure (mu i) := hpi
    exact integral_constant_distance_le mu Z i hi a b
  have hh : |a-b| ≤ 0 := by simpa only [add_zero] using ge_of_tendsto (ha.add hb) hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

/-- A fixed-Q transfer and its true orbital L1 limit give the constants
needed in the g-first, Q-second Cauchy argument. -/
lemma eventual_constant_approximation
    (mu : ∀ i, Measure (X i)) (Z Y : ∀ i, X i → ℝ) (value error : ℝ)
    (remainder : ℕ → ℝ) (hrem : Tendsto remainder atTop (𝓝 0))
    (hlim : Tendsto (fun i => ∫ x, |Y i x-value| ∂mu i) atTop (𝓝 0))
    (htransfer : ∀ᶠ i in atTop, Integrable (Z i) (mu i) ∧
      Integrable (Y i) (mu i) ∧
      (∫ x, |Z i x-Y i x| ∂mu i)≤error+remainder i)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (mu i)) :
    ∀ eta : ℝ, 0<eta → ∀ᶠ i in atTop,
      Integrable (Z i) (mu i) ∧ (∫ x, |Z i x-value| ∂mu i)≤error+eta := by
  intro eta heta
  have hr := (tendsto_order.mp hrem).2 (eta/2) (by linarith)
  have hy := (tendsto_order.mp hlim).2 (eta/2) (by linarith)
  filter_upwards [htransfer,hprob,hr,hy] with i hi hpi hri hyi
  let : IsProbabilityMeasure (mu i) := hpi
  refine ⟨hi.1,?_⟩
  have h1 : Integrable (fun x => |Z i x-Y i x|) (mu i) := (hi.1.sub hi.2.1).abs
  have h2 : Integrable (fun x => |Y i x-value|) (mu i) := (hi.2.1.sub (integrable_const _)).abs
  have hb : (∫ x, |Z i x-value| ∂mu i)≤
      (∫ x, |Z i x-Y i x| ∂mu i)+(∫ x, |Y i x-value| ∂mu i) := by
    calc
      _ ≤ ∫ x, |Z i x-Y i x|+|Y i x-value| ∂mu i := by
        apply integral_mono (hi.1.sub (integrable_const _)).abs (h1.add h2)
        intro x
        exact abs_sub_le _ _ _
      _ = _ := integral_add h1 h2
  linarith [hi.2.2]

lemma quadratic_rapid_error_tendsto (delta : ℕ → ℝ)
    (hdelta : ∀ Q, 0≤delta Q)
    (hrapid : ∃ K : ℝ, 1≤K ∧ ∀ Q : ℕ, 1≤Q → delta Q≤K/(Q : ℝ)^4) :
    Tendsto (fun Q : ℕ => (1+(Q : ℝ)^2)*delta Q) atTop (𝓝 0) := by
  obtain ⟨K,_hK,hKbound⟩ := hrapid
  have h0 : Tendsto (fun Q : ℕ => (Q : ℝ)^0/(Q : ℝ)^4) atTop (𝓝 0) :=
    (tendsto_pow_div_pow_atTop_zero (by norm_num : (0 : ℕ)<4)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun Q : ℕ => (Q : ℝ)^2/(Q : ℝ)^4) atTop (𝓝 0) :=
    (tendsto_pow_div_pow_atTop_zero (by norm_num : (2 : ℕ)<4)).comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun Q : ℕ => K*((Q : ℝ)^0/(Q : ℝ)^4+(Q : ℝ)^2/(Q : ℝ)^4))
      atTop (𝓝 0) := by simpa only [add_zero,mul_zero] using (h0.add h2).const_mul K
  apply squeeze_zero' (Eventually.of_forall (fun Q => mul_nonneg (by positivity) (hdelta Q))) ?_ hup
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  calc
    _ ≤ (1+(Q : ℝ)^2)*(K/(Q : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (hKbound Q hQ) (by positivity)
    _ = _ := by simp only [pow_zero];ring

lemma expectation_tendsto_of_L1 (mu : ∀ i, Measure (X i)) (Z : ∀ i, X i → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (mu i))
    (hZ : ∀ᶠ i in atTop, Integrable (Z i) (mu i)) (m : ℝ)
    (hL1 : Tendsto (fun i => ∫ x, |Z i x-m| ∂mu i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, Z i x ∂mu i) atTop (𝓝 m) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hL1
  filter_upwards [hprob,hZ] with i hpi hi
  let : IsProbabilityMeasure (mu i) := hpi
  have he : (∫ x, Z i x ∂mu i)-m=∫ x, Z i x-m ∂mu i := by
    rw [integral_sub hi (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
  rw [he]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => Z i x-m)

end WP.V5.Spectral.PositiveDensityLimit
