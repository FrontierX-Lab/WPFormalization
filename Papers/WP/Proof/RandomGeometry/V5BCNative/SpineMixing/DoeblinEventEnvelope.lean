import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineMixing.KernelPowerEvents

/-! Shrinking common intervals of genuine finite-step event probabilities.
The interval endpoints are constructed inside the proof at each order. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Brownian.SpineMixing
open Set MeasureTheory ProbabilityTheory

lemma doeblin_event_envelope {α:Type u} [MeasurableSpace α]
    (κ:Kernel α α) [IsMarkovKernel κ] (ν:Measure α) [IsProbabilityMeasure ν]
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (hminor:∀x:α,ENNReal.ofReal ε • ν≤κ x)
    (n:ℕ) (A:Set α) (hA:MeasurableSet A) :
    ∃l r:ℝ,r-l≤(1-ε)^n ∧ ∀x:α,l≤((κ^n) x A).toReal ∧ ((κ^n) x A).toReal≤r := by
  induction n with
  | zero => exact ⟨0,1,by norm_num,fun x=>kernel_pow_event_bounds κ 0 x A⟩
  | succ n ih =>
    obtain ⟨l,r,hwidth,hbounds⟩:=ih
    let m:ℝ:=∫x,((κ^n) x A).toReal ∂ν
    refine ⟨ε*m+(1-ε)*l,ε*m+(1-ε)*r,?_,?_⟩
    · have h:=(mul_le_mul_of_nonneg_left hwidth (sub_nonneg.mpr hε1))
      rw [pow_succ]
      nlinarith
    · intro x
      have he:=probability_minorization_integral_bounds (κ x) ν ε hε hε1 (hminor x)
        (fun y:α=>((κ^n) y A).toReal) (kernel_pow_event_measurable κ n A hA) l r hbounds
      rw [←kernel_pow_event_successor κ n x A hA] at he
      exact he

lemma doeblin_stationary_event_bound {α:Type u} [MeasurableSpace α]
    (κ:Kernel α α) [IsMarkovKernel κ] (ν:Measure α) [IsProbabilityMeasure ν]
    (hν:Kernel.Invariant κ ν) (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (hminor:∀x:α,ENNReal.ofReal ε • ν≤κ x)
    (n:ℕ) (x:α) (A:Set α) (hA:MeasurableSet A) :
    |((κ^n) x A).toReal-(ν A).toReal|≤(1-ε)^n := by
  obtain ⟨l,r,hwidth,hbounds⟩:=doeblin_event_envelope κ ν ε hε hε1 hminor n A hA
  have hi:=integral_global_interval ν (fun y:α=>((κ^n) y A).toReal)
    (kernel_pow_event_measurable κ n A hA) l r hbounds
  rw [invariant_event_integral κ ν hν n A hA] at hi
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_mul] at hi
  apply le_trans (b:=r-l) ?_ hwidth
  apply abs_le.mpr
  constructor <;> linarith [(hbounds x).1,(hbounds x).2,hi.1,hi.2]

end WP.V5.Brownian.SpineMixing
