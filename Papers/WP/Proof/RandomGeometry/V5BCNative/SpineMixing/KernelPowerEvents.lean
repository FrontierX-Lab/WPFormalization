import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineMixing.ResidualBounds
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.Comp

/-! Actual finite Markov iterates and their event observables. No trajectory
space or infinite-chain existence is used by these identities. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Brownian.SpineMixing
open Set MeasureTheory ProbabilityTheory

lemma kernel_pow_markov {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    [IsMarkovKernel κ] (n:ℕ) : IsMarkovKernel (κ^n) := by
  induction n with
  | zero => change IsMarkovKernel Kernel.id;infer_instance
  | succ n ih =>
    let :=ih
    rw [pow_succ]
    change IsMarkovKernel ((κ^n) ∘ₖ κ)
    infer_instance

lemma kernel_pow_event_bounds {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    [IsMarkovKernel κ] (n:ℕ) (x:α) (A:Set α) :
    0≤((κ^n) x A).toReal ∧ ((κ^n) x A).toReal≤1 := by
  let :=kernel_pow_markov κ n
  constructor
  · exact ENNReal.toReal_nonneg
  · have h:((κ^n) x A)≤1:=by simpa only [measure_univ] using measure_mono (μ:=(κ^n) x) (subset_univ A)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa only [ENNReal.ofReal_one] using h)

lemma kernel_pow_event_measurable {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    (n:ℕ) (A:Set α) (hA:MeasurableSet A) : Measurable (fun x:α=>((κ^n) x A).toReal) :=
  ((κ^n).measurable_coe hA).ennreal_toReal

lemma kernel_pow_event_successor {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    [IsMarkovKernel κ] (n:ℕ) (x:α) (A:Set α) (hA:MeasurableSet A) :
    ((κ^(n+1)) x A).toReal=∫y,((κ^n) y A).toReal ∂κ x := by
  let :=kernel_pow_markov κ n
  rw [pow_succ]
  change (((κ^n) ∘ₖ κ) x A).toReal=_
  rw [Kernel.comp_apply' _ _ _ hA]
  exact (integral_toReal ((κ^n).measurable_coe hA).aemeasurable
    (Filter.Eventually.of_forall (fun y=>measure_lt_top ((κ^n) y) A))).symm

lemma kernel_invariant_pow {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    [IsMarkovKernel κ] (ν:Measure α) (hν:Kernel.Invariant κ ν) (n:ℕ) :
    Kernel.Invariant (κ^n) ν := by
  induction n with
  | zero =>
    change ν.bind (fun x=>Kernel.id x)=ν
    simp only [Kernel.id_apply]
    exact Measure.bind_dirac
  | succ n ih =>
    let :=kernel_pow_markov κ n
    rw [pow_succ]
    exact ih.comp hν

lemma invariant_event_integral {α:Type u} [MeasurableSpace α] (κ:Kernel α α)
    [IsMarkovKernel κ] (ν:Measure α) (hν:Kernel.Invariant κ ν)
    (n:ℕ) (A:Set α) (hA:MeasurableSet A) :
    (∫x,((κ^n) x A).toReal ∂ν)=(ν A).toReal := by
  let :=kernel_pow_markov κ n
  have he:=congrArg (fun μ:Measure α=>μ A) (kernel_invariant_pow κ ν hν n).def
  rw [Measure.bind_apply hA (κ^n).aemeasurable] at he
  rw [integral_toReal ((κ^n).measurable_coe hA).aemeasurable
    (Filter.Eventually.of_forall (fun x=>measure_lt_top ((κ^n) x) A)),he]

end WP.V5.Brownian.SpineMixing
