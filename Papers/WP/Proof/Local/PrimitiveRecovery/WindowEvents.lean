import Papers.WP.Proof.Local.PrimitiveRecovery.UniformEvents
import Papers.WP.Proof.Local.TupleIntegral.WindowTests
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped Classical
namespace WP.V5.Local.PrimitiveRecovery
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.Factorial.ExpectedProof

/-- The original ordered factorial measure lies in the literal window cube;
no injectivity restriction is imposed on the domain of the source test. -/
theorem ordered_factorial_supported_window (q : Configuration PSL2) (R : ℝ) (j : ℕ)
    (hq : ∀ a∈q.atoms, a∈window R) :
    orderedFactorialMeasure q j (tupleWindow R j)ᶜ=0 := by
  unfold orderedFactorialMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro t _
  have ht : (fun i => (t.val i).val)∈tupleWindow R j := fun i => hq _ (t.val i).property
  have hn : (fun i => (t.val i).val)∉(tupleWindow R j)ᶜ := fun h => h ht
  simp only [Measure.dirac_apply' _ (measurableSet_tupleWindow R j).compl,
    Set.indicator_of_notMem hn]

theorem actual_expected_factorial_supported_window (ρ : Measure SurfaceGroup) (R : ℝ) (j : ℕ) :
    expectedFactorialMeasure (ρ.map (fun Γ => primitiveConfigurationExact Γ R)) j
      (tupleWindow R j)ᶜ=0 := by
  rw [expectedFactorialMeasure,Measure.bind_apply (measurableSet_tupleWindow R j).compl
    (WP.V5.Local.Factorial.ExpectedProof.measurable_orderedFactorialMeasure j).aemeasurable]
  have hf : Measurable (fun q : Configuration PSL2 =>
      orderedFactorialMeasure q j (tupleWindow R j)ᶜ) :=
    (Measure.measurable_coe (measurableSet_tupleWindow R j).compl).comp
      (WP.V5.Local.Factorial.ExpectedProof.measurable_orderedFactorialMeasure j)
  have hmap : (∫⁻ q : Configuration PSL2, orderedFactorialMeasure q j (tupleWindow R j)ᶜ
      ∂ρ.map (fun Γ => primitiveConfigurationExact Γ R))=
      ∫⁻ Γ, orderedFactorialMeasure (primitiveConfigurationExact Γ R) j (tupleWindow R j)ᶜ ∂ρ :=
    lintegral_map hf (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R)
  rw [hmap]
  have hz (Γ : SurfaceGroup) : orderedFactorialMeasure (primitiveConfigurationExact Γ R) j
      (tupleWindow R j)ᶜ=0 := ordered_factorial_supported_window _ R j
    (fun a ha => ((mem_primitiveConfigurationExact Γ R a).mp ha).2)
  simp only [hz,lintegral_zero]

def windowEventTest (R : ℝ) (j : ℕ) (S : Set (Fin j → PSL2)) : WindowTuple R j → ℝ :=
  fun a => S.indicator (fun _ => 1) a.val

theorem windowEventTest_measurable (R : ℝ) (j : ℕ) (S : Set (Fin j → PSL2))
    (hS : MeasurableSet S) : Measurable (windowEventTest R j S) :=
  (measurable_const.indicator hS).comp measurable_subtype_coe

theorem windowEventTest_norm_le_one (R : ℝ) (j : ℕ) (S : Set (Fin j → PSL2))
    (a : WindowTuple R j) : ‖windowEventTest R j S a‖≤1 := by
  by_cases ha : a.val∈S <;> simp [windowEventTest,Set.indicator,ha]

/-- The ORIGINAL ambient factorial-event mass is tested on the paper's exact
WindowTuple domain. No normalization or guessed outside-window measurability. -/
theorem integral_windowEventTest (R : ℝ) (j : ℕ) (μ : Measure (Fin j → PSL2)) (hμ : μ (tupleWindow R j)ᶜ=0)
    (S : Set (Fin j → PSL2)) (hS : MeasurableSet S) :
    (∫ a, extendWindowTest (windowEventTest R j S) a ∂μ)=(μ S).toReal := by
  have hf : extendWindowTest (windowEventTest R j S)=
      (S∩tupleWindow R j).indicator (fun _ => (1 : ℝ)) := by
    funext a
    by_cases hw : a∈tupleWindow R j
    · simp [extendWindowTest,windowEventTest,Set.indicator,hw]
    · simp [extendWindowTest,Set.indicator,hw]
  rw [hf]
  have hm : μ (S∩tupleWindow R j)=μ S := by
    have hr : μ.restrict (tupleWindow R j)=μ :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];exact hμ)
    rw [←Measure.restrict_apply hS,hr]
  simpa only [smul_eq_mul,mul_one,measureReal_def,hm] using
    (integral_indicator_const (μ:=μ) (1 : ℝ) (hS.inter (measurableSet_tupleWindow R j)))
end WP.V5.Local.PrimitiveRecovery
