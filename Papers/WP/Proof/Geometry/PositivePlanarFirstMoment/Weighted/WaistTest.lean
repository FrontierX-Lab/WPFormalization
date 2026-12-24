import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Repetition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.SimpleWaist

lemma waist_weight_measurable (W : ℝ→ℝ) (hW : Measurable W) :
    Measurable (simpleWaistWeight W) := by
  unfold simpleWaistWeight
  apply Measurable.tsum
  intro m
  fun_prop

/-- Away from zero the ORIGINAL complete repetition sum has one common
bound. The finite expression used in the proof equals the original sum. -/
lemma waist_weight_box_bound (W : ℝ→ℝ) (hc : Continuous W) (hs : HasCompactSupport W)
    (d : ℝ) (hd : 0<d) :
    ∃C : ℝ,0<C ∧ ∀t : ℝ,d≤t → |simpleWaistWeight W t|≤C := by
  obtain ⟨R,M,hR,hM,hbound,hzero⟩ := compact_test_bounds W hc hs
  let N0 : ℕ := ⌊R/d⌋₊+1
  refine ⟨2*M*(N0 : ℝ)+1,by positivity,?_⟩
  intro t hdt
  have ht : 0<t := hd.trans_le hdt
  let N : ℕ := ⌊R/t⌋₊+1
  have hN : N≤N0 := by
    apply Nat.add_le_add_right
    exact Nat.floor_mono (div_le_div_of_nonneg_left (by linarith : 0≤R) hd hdt)
  have hNr : (N : ℝ)≤N0 := by exact_mod_cast hN
  calc
    _ ≤ ∑m∈Finset.range N,|t*W (((m : ℝ)+1)*t)/Real.sinh (((m : ℝ)+1)*t/2)| := by
      rw [waist_eq_finite_sum W R t hR ht hzero]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_m∈Finset.range N,2*M := by
      apply Finset.sum_le_sum
      intro m _
      exact (waist_summand_bound W M t hM.le hbound ht m).trans
        (div_le_self (by positivity) (by have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m;linarith))
    _ = (N : ℝ)*(2*M) := by simp
    _ ≤ 2*M*(N0 : ℝ)+1 := by nlinarith

/-- The source closed truncation [d,T] is bounded Borel on every physical
window [0,T], retaining both endpoints and every repetition. -/
lemma truncated_waist_test (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (d T : ℝ) (hd : 0<d) :
    Measurable ((Icc d T).indicator (simpleWaistWeight W)) ∧
      ∃C : ℝ,0<C ∧ ∀t∈Icc (0 : ℝ) T,|(Icc d T).indicator (simpleWaistWeight W) t|≤C := by
  refine ⟨(waist_weight_measurable W hsmooth.continuous.measurable).indicator measurableSet_Icc,?_⟩
  obtain ⟨C,hC,hbound⟩ := waist_weight_box_bound W hsmooth.continuous hsupport d hd
  refine ⟨C,hC,?_⟩
  intro t _
  by_cases ht : t∈Icc d T
  · rw [Set.indicator_of_mem ht]
    exact hbound t ht.1
  · rw [Set.indicator_of_notMem ht,abs_zero]
    exact hC.le

end WP.V5.Stage1.PositivePlanar.Weighted
