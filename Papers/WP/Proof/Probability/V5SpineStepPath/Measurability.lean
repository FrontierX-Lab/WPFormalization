import Papers.WP.Proof.Probability.V5SpineStepPath.FiniteStep

/-! Measurability for the ORIGINAL coordinate sigma of the reviewed J1 Path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.Probability.SpineStepPath
open SpineClassicalProposal

lemma measurable_stepPath {Ω : Type} [MeasurableSpace Ω] (D : ℕ → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (n : ℕ) : Measurable (stepPath D n) := by
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro t
  change Measurable (fun ω => (stepPath D n ω).val t)
  simp_rw [stepPath_val]
  exact (Finset.measurable_fun_sum _ (fun i _ => hD i)).div_const _

lemma stepPath_zero {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (stepPath D n ω).val ⟨0,by norm_num⟩=0 := by
  rw [stepPath_val]
  simp only [scaledSum,mul_zero,Nat.floor_zero,Finset.range_zero,Finset.sum_empty,zero_div]

lemma stepPath_one {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (stepPath D n ω).val ⟨1,by norm_num⟩=
      (∑ i ∈ Finset.range (n+1), D i ω)/Real.sqrt ((n+1 : ℕ) : ℝ) := by
  rw [stepPath_val]
  simp only [scaledSum,mul_one,Nat.floor_natCast]

/-- One sample really jumps at the final endpoint. The carrier has not been
silently restricted to left-continuous-at1 paths. -/
lemma one_sample_value (c : ℝ) (t : Time) :
    (stepPath (fun _ (_ : Unit) => c) 0 ()).val t=heaviside 1 c t := by
  simp only [stepPath,stepValue,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,Nat.cast_one,div_one,Real.sqrt_one]

end WP.Probability.SpineStepPath
