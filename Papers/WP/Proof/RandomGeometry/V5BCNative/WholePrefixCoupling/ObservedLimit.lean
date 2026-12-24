import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.CountableWeakLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Move between almost sure convergence and observed weak laws, and
reattach a full limit sample to its already selected observation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory Topology

namespace WP.V5.Brownian.BC.WholePrefixCoupling

/-- Almost sure convergence on one space gives weak convergence of
the laws of those same observations. -/
theorem tendsto_probability_map_of_ae
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] (Q : ProbabilityMeasure Ω)
    (X : ℕ → Ω → E) (Y : Ω → E)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hA : ∀ᵐ w ∂Q.toMeasure, Tendsto (fun n => X n w) atTop (𝓝 (Y w))) :
    Tendsto (fun n => Q.map (X n)) atTop (𝓝 (Q.map Y)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  have hTest := tendsto_integral_of_dominated_convergence (μ:=Q.toMeasure) (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (hX n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (fun w => g.norm_coe_le_norm (X n w)))
    (by filter_upwards [hA] with w hw; exact g.continuous.continuousAt.tendsto.comp hw)
  have hEq (f : Ω → E) (hf : Measurable f) :
      (∫ w, g w ∂(Q.map f).toMeasure) = ∫ w, g (f w) ∂Q.toMeasure :=
    integral_map hf.aemeasurable g.continuous.measurable.aestronglyMeasurable
  simpa only [hEq (X _) (hX _),hEq Y hY,Function.comp_def] using hTest

/-- Attach a full limit sample by disintegration without changing the
previously selected joint law or its observable limiting value. -/
theorem exists_observed_limit_augmentation
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace E] [MeasurableEq E]
    (Q : ProbabilityMeasure Ω) (μ : ProbabilityMeasure A)
    (f : A → E) (v : Ω → E) (hf : Measurable f) (hv : Measurable v)
    (hLaw : Q.toMeasure.map v = μ.toMeasure.map f) :
    ∃ R : ProbabilityMeasure (Ω×A), R.toMeasure.map Prod.fst = Q.toMeasure ∧
      R.toMeasure.map Prod.snd = μ.toMeasure ∧
      (∀ᵐ w ∂ R.toMeasure, f w.2 = v w.1) := by
  let κ := (graphKernel μ.toMeasure f).comap v hv
  let R : ProbabilityMeasure (Ω×A) := ⟨Q.toMeasure ⊗ₘ κ,inferInstance⟩
  refine ⟨R,Measure.fst_compProd Q.toMeasure κ,?_,?_⟩
  · change (Q.toMeasure ⊗ₘ κ).snd = μ.toMeasure
    rw [Measure.snd_compProd]
    change ((graphKernel μ.toMeasure f).comap v hv) ∘ₘ Q.toMeasure = μ.toMeasure
    rw [kernel_comap_comp_map,hLaw,graphKernel_comp _ _ hf]
  · change ∀ᵐ w ∂ (Q.toMeasure ⊗ₘ κ), f w.2 = v w.1
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (hf.comp measurable_snd) (hv.comp measurable_fst))
    change ∀ᵐ w ∂Q.toMeasure, ∀ᵐ a ∂ graphKernel μ.toMeasure f (v w), f a = v w
    have h : ∀ᵐ e ∂ (Q.toMeasure.map v), ∀ᵐ a ∂ graphKernel μ.toMeasure f e, f a = e := by
      rw [hLaw]
      exact graphKernel_fibre μ.toMeasure f hf
    exact ae_of_ae_map hv.aemeasurable h

/-- Observing only the first coordinate of a weakly extracted pair
recovers its already known limit law. -/
theorem observed_first_limit_eq
    {E D : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    (P : ℕ → ProbabilityMeasure (E×D)) (ρ : ProbabilityMeasure (E×D))
    (ν : ProbabilityMeasure E) (k : ℕ → ℕ) (hk : StrictMono k)
    (h : Tendsto (P ∘ k) atTop (𝓝 ρ))
    (hE : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 ν)) :
    ρ.toMeasure.map Prod.fst = ν.toMeasure := by
  have hF := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst
  have hV : ρ.map Prod.fst = ν := tendsto_nhds_unique hF (hE.comp hk.tendsto_atTop)
  exact congrArg ProbabilityMeasure.toMeasure hV

/-- Realize a prescribed weak observation limit together with the
exact prelimit raw sample laws. -/
theorem exists_raw_coupling_of_observation_tendsto
    {A E : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure A) (f : ℕ → A → E) (hf : ∀ n, Measurable (f n))
    (ν : ProbabilityMeasure E) (hWeak : Tendsto (fun n => (μ n).map (f n)) atTop (𝓝 ν)) :
    ∃ Q : ProbabilityMeasure (((ℕ→E)×E)×(ℕ→A)),
      Q.toMeasure.map (fun p => p.1.2) = ν.toMeasure ∧
      (∀ n, Q.toMeasure.map (fun p => p.2 n) = (μ n).toMeasure) ∧
      (∀ᵐ p ∂Q.toMeasure, Tendsto (fun n => f n (p.2 n)) atTop (𝓝 p.1.2)) := by
  obtain ⟨R,hLaw,hLimLaw,hA⟩ := WP.V5.Brownian.Classical.skorokhod_representation
    (fun n => (μ n).map (f n)) ν hWeak
  let v (n : ℕ) (p : (ℕ→E)×E) := p.1 n
  have hv (n : ℕ) : Measurable (v n) := (measurable_pi_apply n).comp measurable_fst
  obtain ⟨Q,hQ,hR,hTrees,hJoint⟩ := exists_countable_graph_lift R.toMeasure
    (fun n => (μ n).toMeasure) f v hf hv hLaw
  refine ⟨⟨Q,hQ⟩,?_,hTrees,?_⟩
  · change Q.map (Prod.snd ∘ Prod.fst) = ν.toMeasure
    rw [←Measure.map_map measurable_snd measurable_fst,hR,hLimLaw]
  · change ∀ᵐ p ∂Q, Tendsto (fun n => f n (p.2 n)) atTop (𝓝 p.1.2)
    have hLift : ∀ᵐ p ∂Q, Tendsto p.1.1 atTop (𝓝 p.1.2) := by
      have h : ∀ᵐ p ∂Q.map Prod.fst, Tendsto p.1 atTop (𝓝 p.2) := by rw [hR]; exact hA
      exact ae_of_ae_map (μ:=Q) (p:=fun p : (ℕ→E)×E => Tendsto p.1 atTop (𝓝 p.2))
        measurable_fst.aemeasurable h
    filter_upwards [hJoint,hLift] with p hp ht
    exact ht.congr (fun n => (hp n).symm)

end WP.V5.Brownian.BC.WholePrefixCoupling
