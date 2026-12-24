import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryConditionalMean.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Actual noncoboundary input: for fixed a and any real additive correction,
the sibling-angle zeros of the genuine logarithmic increment are countable.
No conditional-variance property is assumed or externalized. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryNoncoboundary
open Common

lemma countable_sine_level (r : ℝ) : Set.Countable {x : ℝ | Real.sin x=r} := by
  classical
  by_cases h : ∃ y : ℝ, Real.sin y=r
  · obtain ⟨y,hy⟩ := h
    apply ((Set.countable_range (fun k : ℤ => 2*(k : ℝ)*Real.pi+y)).union
      (Set.countable_range (fun k : ℤ => (2*(k : ℝ)+1)*Real.pi-y))).mono
    intro x hx
    obtain ⟨k,hk|hk⟩ := Real.sin_eq_sin_iff.mp (hy.trans hx.symm)
    · exact Or.inl ⟨k,hk.symm⟩
    · exact Or.inr ⟨k,hk.symm⟩
  · have he : {x : ℝ | Real.sin x=r}=∅ := by
      ext x
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun hx => h ⟨x,hx⟩
    rw [he]
    exact Set.countable_empty

lemma countable_shifted_sine_level (a r : ℝ) :
    Set.Countable {b : ℝ | Real.sin (a+b)=r} :=
  (countable_sine_level r).preimage (fun _ _ h => by linarith)

lemma countable_label_zero_set (a k : ℝ) (ha : 0<a) (haπ : a<Real.pi) :
    Set.Countable {b : ℝ | 0<b ∧ a+b<Real.pi ∧ leftLabelIncrement a b+k=0} := by
  apply (countable_shifted_sine_level a (Real.sin a/Real.exp (-k/2))).mono
  intro b hb
  have hs : 0<Real.sin (a+b) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) hb.2.1
  have hsa : 0<Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha haπ
  have he : Real.log (Real.sin a/Real.sin (a+b)) = -k/2 := by
    have hz := hb.2.2
    unfold leftLabelIncrement at hz
    linarith
  have hq : Real.sin a/Real.sin (a+b)=Real.exp (-k/2) := by
    have hh := congrArg Real.exp he
    rw [Real.exp_log (div_pos hsa hs)] at hh
    exact hh
  apply (eq_div_iff (Real.exp_pos _).ne').mpr
  rw [mul_comm]
  exact ((div_eq_iff hs.ne').mp hq).symm

lemma sibling_zero_set_ae (a k : ℝ) (ha : 0<a) (haπ : a<Real.pi) :
    ∀ᵐ b : ℝ ∂volume, 0<b → a+b<Real.pi → leftLabelIncrement a b+k≠0 := by
  have hz := (countable_label_zero_set a k ha haπ).measure_zero (μ:=volume)
  rw [measure_eq_zero_iff_ae_notMem] at hz
  filter_upwards [hz] with b hb hpos hsum heq
  exact hb ⟨hpos,hsum,heq⟩

end WP.V5.Brownian.BC.StationaryNoncoboundary
