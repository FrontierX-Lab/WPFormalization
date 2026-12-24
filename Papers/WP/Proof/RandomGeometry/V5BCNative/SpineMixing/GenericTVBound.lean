import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineMixing.DoeblinEventEnvelope
import Papers.WP.Proof.Probability.V5BrownianClassicalStatements

/-! Sup-EVENT total variation, using the ORIGINAL Brownian convention.
No factor two and no deferred maximal-coupling theorem are used. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Brownian.SpineMixing
open Set MeasureTheory ProbabilityTheory

lemma probability_tv_nonneg {α:Type u} [MeasurableSpace α] (P Q:ProbabilityMeasure α) :
    0≤WP.V5.Brownian.Classical.totalVariationDistance P Q := by
  unfold WP.V5.Brownian.Classical.totalVariationDistance
  have hb:BddAbove {r:ℝ | ∃A:Set α,MeasurableSet A ∧ r=|P.toMeasure.real A-Q.toMeasure.real A|} := by
    refine ⟨1,?_⟩
    rintro r ⟨A,_,rfl⟩
    apply abs_le.mpr
    constructor <;> linarith [measureReal_nonneg (μ:=P.toMeasure) (s:=A),
      measureReal_nonneg (μ:=Q.toMeasure) (s:=A),measureReal_le_one (μ:=P.toMeasure) (s:=A),
      measureReal_le_one (μ:=Q.toMeasure) (s:=A)]
  apply le_csSup hb
  exact ⟨∅,MeasurableSet.empty,by simp⟩

lemma doeblin_tv_bound {α:Type u} [MeasurableSpace α]
    (κ:Kernel α α) [IsMarkovKernel κ] (ν:Measure α) [IsProbabilityMeasure ν]
    (hν:Kernel.Invariant κ ν) (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (hminor:∀x:α,ENNReal.ofReal ε • ν≤κ x) (n:ℕ) (x:α) :
    WP.V5.Brownian.Classical.totalVariationDistance
      ⟨(κ^n) x,by let :=kernel_pow_markov κ n;infer_instance⟩
      ⟨ν,inferInstance⟩≤(1-ε)^n := by
  unfold WP.V5.Brownian.Classical.totalVariationDistance
  apply csSup_le
  · exact ⟨0,∅,MeasurableSet.empty,by simp⟩
  · rintro r ⟨A,hA,rfl⟩
    exact doeblin_stationary_event_bound κ ν hν ε hε hε1 hminor n x A hA

end WP.V5.Brownian.SpineMixing
