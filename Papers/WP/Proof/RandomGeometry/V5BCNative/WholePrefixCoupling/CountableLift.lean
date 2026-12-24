import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.GraphKernel
import Mathlib.Probability.ProductMeasure

/-! Countable disintegration along the exact finite-tree observations
of a common contour path coupling. All sampled raw coordinates retain
the actual marginals and reproduce their original observable values. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace WP.V5.Brownian.BC.WholePrefixCoupling

private theorem measurable_probabilities_of_piSystem {Ω X : Type*}
    [MeasurableSpace Ω] [m : MeasurableSpace X]
    (c : Set (Set X)) (hc : IsPiSystem c) (hGen : m = generateFrom c)
    (μ : Ω → Measure X) [∀ q, IsProbabilityMeasure (μ q)]
    (hBox : ∀ s ∈ c, Measurable (fun q => μ q s)) : Measurable μ := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  induction s, hs using MeasurableSpace.induction_on_inter hGen hc with
  | empty => simp
  | basic s hs => exact hBox s hs
  | compl s hs h =>
    simp_rw [measure_compl hs (measure_ne_top _ _),measure_univ]
    exact h.const_sub 1
  | iUnion t hDisj hT h =>
    simp_rw [measure_iUnion hDisj hT]
    exact Measurable.tsum h

private theorem measurable_finite_kernel_product {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun q => Measure.pi (fun i => κ i q)) := by
  apply measurable_probabilities_of_piSystem _ isPiSystem_pi generateFrom_pi.symm
  rintro _ ⟨B,hB,rfl⟩
  have h (i : ι) : MeasurableSet (B i) := hB i (mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (κ i).measurable_coe (h i)

private def countableMarkovProduct {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] : Kernel Ω (∀ i, X i) where
  toFun q := Measure.infinitePi fun i => κ i q
  measurable' := by
    apply measurable_probabilities_of_piSystem (measurableCylinders X) isPiSystem_measurableCylinders
      generateFrom_measurableCylinders.symm
    intro T hT
    obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders T).mp hT
    simp_rw [Measure.infinitePi_cylinder _ hB]
    exact (Measure.measurable_coe hB).comp (measurable_finite_kernel_product (fun i : s => κ i))

private instance countableMarkovProduct_markov {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (countableMarkovProduct κ) :=
  ⟨fun q => (inferInstance : IsProbabilityMeasure (Measure.infinitePi (fun i => κ i q)))⟩

private theorem countableMarkovProduct_apply_map_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] (n : ℕ) (q : Ω) :
    ((countableMarkovProduct κ) q).map (fun x => x n) = κ n q :=
  Measure.infinitePi_map_eval (fun i => κ i q) n

private theorem countableMarkovProduct_map_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (κ : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (κ i)] (n : ℕ) :
    (countableMarkovProduct κ).map (fun x => x n) = κ n := by
  ext q s hs
  rw [Kernel.map_apply _ (measurable_pi_apply n)]
  exact congrArg (fun m : Measure (X n) => m s) (countableMarkovProduct_apply_map_eval κ n q)

/-- Lift each observed coordinate of a joint path coupling to a raw
sample with the specified actual law. Every coordinate of the new raw
sequence reads back its identical observed value almost surely. -/
theorem exists_countable_graph_lift
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] [MeasurableSpace E] [MeasurableEq E]
    (R : Measure Ω) [IsProbabilityMeasure R]
    (μ : ℕ → Measure A) [∀ n, IsProbabilityMeasure (μ n)]
    (f : ℕ → A → E) (v : ℕ → Ω → E) (hf : ∀ n, Measurable (f n)) (hv : ∀ n, Measurable (v n))
    (hLaw : ∀ n, R.map (v n) = (μ n).map (f n)) :
    ∃ Q : Measure (Ω×(ℕ→A)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = R ∧
      (∀ n, Q.map (fun p => p.2 n) = μ n) ∧
      ∀ᵐ p ∂ Q, ∀ n, f n (p.2 n) = v n p.1 := by
  let κ (n : ℕ) := (graphKernel (μ n) (f n)).comap (v n) (hv n)
  let J := countableMarkovProduct κ
  let Q := R ⊗ₘ J
  refine ⟨Q,inferInstance,Measure.fst_compProd R J,?_,?_⟩
  · intro n
    have hEval : Measurable (fun x : ℕ→A => x n) := measurable_pi_apply n
    change Q.map ((fun x : ℕ→A => x n) ∘ Prod.snd) = μ n
    rw [←Measure.map_map hEval measurable_snd]
    change Q.snd.map (fun x => x n) = μ n
    rw [Measure.snd_compProd,Measure.map_comp _ _ hEval,countableMarkovProduct_map_eval]
    change ((graphKernel (μ n) (f n)).comap (v n) (hv n)) ∘ₘ R = μ n
    rw [kernel_comap_comp_map,hLaw n,graphKernel_comp _ _ (hf n)]
  · apply ae_all_iff.mpr
    intro n
    have hEq : MeasurableSet {p : Ω×(ℕ→A) | f n (p.2 n) = v n p.1} :=
      measurableSet_eq_fun ((hf n).comp ((measurable_pi_apply n).comp measurable_snd))
        ((hv n).comp measurable_fst)
    apply Measure.ae_compProd_of_ae_ae hEq
    have hFib : ∀ᵐ w ∂ R, ∀ᵐ a ∂ graphKernel (μ n) (f n) (v n w), f n a = v n w := by
      have hP : ∀ᵐ e ∂ R.map (v n), ∀ᵐ a ∂ graphKernel (μ n) (f n) e, f n a = e := by
        rw [hLaw n]
        exact graphKernel_fibre (μ n) (f n) (hf n)
      exact ae_of_ae_map (p := fun e => ∀ᵐ a ∂ graphKernel (μ n) (f n) e, f n a = e)
        (hv n).aemeasurable hP
    filter_upwards [hFib] with w hw
    have heval : ((J w).map (fun b => b n)) = graphKernel (μ n) (f n) (v n w) :=
      countableMarkovProduct_apply_map_eval κ n w
    have hlaw : ∀ᵐ a ∂ (J w).map (fun b => b n), f n a = v n w := by rw [heval]; exact hw
    have hEval : Measurable (fun b : ℕ→A => b n) := measurable_pi_apply n
    exact ae_of_ae_map (μ:=J w) (p := fun a : A => f n a = v n w) hEval.aemeasurable hlaw

end WP.V5.Brownian.BC.WholePrefixCoupling
