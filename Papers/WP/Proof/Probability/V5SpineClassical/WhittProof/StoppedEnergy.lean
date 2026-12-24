import Mathlib

/-! A bounded-slope energy and the discrete optional-bracket stopping estimate. -/

noncomputable section
namespace WP.Probability.SpineClassical
open Finset

/-- The slope of the quadratic energy truncated to linear growth outside [-1,1]. -/
def stoppedEnergySlope (x : ℝ) : ℝ := max (-1) (min x 1)

/-- The best value of `u*x-u^2/2` for `u` between -1 and 1. -/
def stoppedEnergy (x : ℝ) : ℝ := stoppedEnergySlope x*x - (stoppedEnergySlope x)^2/2

lemma stoppedEnergySlope_bound (x : ℝ) : |stoppedEnergySlope x| ≤ 1 := by
  rw [abs_le]
  refine ⟨le_max_left _ _,?_⟩
  apply max_le (by norm_num) (min_le_right _ _)

lemma continuous_stoppedEnergySlope : Continuous stoppedEnergySlope :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma stoppedEnergySlope_optimal (x u : ℝ) (hu : |u| ≤ 1) :
    (u - stoppedEnergySlope x)*(x-stoppedEnergySlope x) ≤ 0 := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  rcases le_total x (-1) with hx | hx
  · have he : stoppedEnergySlope x = -1 := by
      unfold stoppedEnergySlope
      rw [min_eq_left (hx.trans (by norm_num)),max_eq_left hx]
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rcases le_total x 1 with hx₁ | hx₁
  · simp only [stoppedEnergySlope,min_eq_left hx₁,max_eq_right hx,sub_self,mul_zero,le_rfl]
  · simp only [stoppedEnergySlope,min_eq_right hx₁,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu₂) (sub_nonneg.mpr hx₁)

lemma le_stoppedEnergy_of_abs_le_one (x u : ℝ) (hu : |u| ≤ 1) :
    u*x-u^2/2 ≤ stoppedEnergy x := by
  unfold stoppedEnergy
  nlinarith only [stoppedEnergySlope_optimal x u hu,sq_nonneg (u-stoppedEnergySlope x)]

lemma stoppedEnergy_nonneg (x : ℝ) : 0 ≤ stoppedEnergy x := by
  simpa only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero] using
    le_stoppedEnergy_of_abs_le_one x 0 (by norm_num)

lemma stoppedEnergy_zero : stoppedEnergy 0 = 0 := by norm_num [stoppedEnergy,stoppedEnergySlope]

lemma stoppedEnergy_remainder_quad (x d : ℝ) :
    stoppedEnergy (x+d)-stoppedEnergy x-stoppedEnergySlope x*d ≤ d^2/2 := by
  let v := stoppedEnergySlope (x+d)
  have hOpt := stoppedEnergySlope_optimal x v (stoppedEnergySlope_bound (x+d))
  change v*(x+d)-v^2/2-(stoppedEnergySlope x*x-(stoppedEnergySlope x)^2/2)-
    stoppedEnergySlope x*d ≤ d^2/2
  nlinarith only [hOpt,sq_nonneg (d-(v-stoppedEnergySlope x))]

lemma stoppedEnergy_remainder_abs (x d : ℝ) :
    stoppedEnergy (x+d)-stoppedEnergy x-stoppedEnergySlope x*d ≤ 2*|d| := by
  let v := stoppedEnergySlope (x+d)
  have hv := stoppedEnergySlope_bound (x+d)
  have hu := stoppedEnergySlope_bound x
  have hV : v*d ≤ |d| := by
    calc
      _ ≤ |v*d| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hv
  have hU : -(stoppedEnergySlope x*d) ≤ |d| := by
    calc
      _ ≤ |stoppedEnergySlope x*d| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu
  have he := le_stoppedEnergy_of_abs_le_one x v hv
  change v*(x+d)-v^2/2-stoppedEnergy x-stoppedEnergySlope x*d ≤ 2*|d|
  linarith only [he,hV,hU,mul_add v x d]

lemma stoppedEnergy_ge_at_crossing (x a : ℝ) (ha : 0 < a) (hx : a ≤ |x|) :
    (min a 1)*a-(min a 1)^2/2 ≤ stoppedEnergy x := by
  let r := min a 1
  have hr : 0 ≤ r := le_min ha.le zero_le_one
  have hr₁ : r ≤ 1 := min_le_right _ _
  rcases le_total 0 x with h | h
  · have h' := le_stoppedEnergy_of_abs_le_one x r (by rwa [abs_of_nonneg hr])
    rw [abs_of_nonneg h] at hx
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hx hr) _).trans h'
  · have h' := le_stoppedEnergy_of_abs_le_one x (-r) (by rwa [abs_neg,abs_of_nonneg hr])
    rw [abs_of_nonpos h] at hx
    have hMul := mul_le_mul_of_nonneg_left hx hr
    dsimp only [r] at hMul h'
    nlinarith only [hMul,h']

lemma stoppedEnergy_crossing_threshold_pos (a : ℝ) (ha : 0 < a) :
    0 < (min a 1)*a-(min a 1)^2/2 := by
  let r := min a 1
  have hr : 0 < r := lt_min ha zero_lt_one
  have hra : r ≤ a := min_le_left _ _
  have h : 0 < r*(a-r/2) := mul_pos hr (by linarith)
  nlinarith only [h]

def stoppedEnergyFirstIndex (N : ℕ) (bad : ℕ → Prop) : ℕ := by
  classical
  exact Nat.find (show ∃ k, k = N ∨ bad k from ⟨N,Or.inl rfl⟩)

lemma stoppedEnergyFirstIndex_le (N : ℕ) (bad : ℕ → Prop) :
    stoppedEnergyFirstIndex N bad ≤ N := by
  classical
  exact Nat.find_min' _ (Or.inl rfl)

lemma stoppedEnergyFirstIndex_gt (N i : ℕ) (bad : ℕ → Prop) :
    i < stoppedEnergyFirstIndex N bad ↔ i < N ∧ ∀ j ≤ i, ¬ bad j := by
  classical
  constructor
  · intro hi
    refine ⟨hi.trans_le (stoppedEnergyFirstIndex_le N bad),?_⟩
    intro j hj hbad
    have h := Nat.find_min' (show ∃ k, k = N ∨ bad k from ⟨N,Or.inl rfl⟩) (Or.inr hbad)
    change stoppedEnergyFirstIndex N bad ≤ j at h
    omega
  · rintro ⟨hi,hgood⟩
    by_contra h
    have hs := Nat.find_spec (show ∃ k, k = N ∨ bad k from ⟨N,Or.inl rfl⟩)
    change stoppedEnergyFirstIndex N bad = N ∨ bad (stoppedEnergyFirstIndex N bad) at hs
    exact hs.elim (fun hEq => by omega) (hgood _ (le_of_not_gt h))

lemma stoppedEnergyFirstIndex_bad_of_lt (N : ℕ) (bad : ℕ → Prop)
    (h : stoppedEnergyFirstIndex N bad < N) : bad (stoppedEnergyFirstIndex N bad) := by
  classical
  have hs := Nat.find_spec (show ∃ k, k=N ∨ bad k from ⟨N,Or.inl rfl⟩)
  exact hs.resolve_left (ne_of_lt h)

lemma stoppedEnergy_telescope (u : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    stoppedEnergy (u k) - stoppedEnergy (u 0) = ∑ i ∈ range N,
      if i < k then stoppedEnergy (u (i+1))-stoppedEnergy (u i) else 0 := by
  induction N with
  | zero => simp [Nat.eq_zero_of_le_zero hk]
  | succ N ih =>
    by_cases h : N < k
    · have he : k = N+1 := by omega
      subst k
      have hh : ∀ i ∈ range (N+1), i < N+1 := fun i hi => mem_range.mp hi
      simp only [sum_congr rfl (fun i hi => ite_eq_left (hh i hi))]
      exact (sum_range_sub (fun i => stoppedEnergy (u i)) (N+1)).symm
    · rw [sum_range_succ,ite_eq_right h,add_zero]
      exact ih (by omega)

end WP.Probability.SpineClassical

namespace WP.Probability.SpineClassical
open Finset

lemma sum_range_prefix_indicator (f : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    (∑ i ∈ range N, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

/-- Stop after the first crossed position or optional bracket. Only the step
that crosses a threshold can consume the linear bound for the energy. -/
theorem stopped_energy_upper (N : ℕ) (u d : ℕ → ℝ) (h₀ : u 0 = 0)
    (hu : ∀ i, u (i+1) = u i+d i) (a b J : ℝ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hd : ∀ i < N, |d i| ≤ J) :
    let v := fun k => ∑ i ∈ range k,(d i)^2
    let τ := stoppedEnergyFirstIndex N (fun k => a ≤ |u k| ∨ b < v k)
    stoppedEnergy (u τ) ≤
      (∑ i ∈ range N, if i < τ then stoppedEnergySlope (u i)*d i else 0) + b/2 + 2*J := by
  classical
  intro v τ
  let bad (k : ℕ) := a ≤ |u k| ∨ b < v k
  have hτ : τ ≤ N := stoppedEnergyFirstIndex_le N bad
  let r (i : ℕ) := stoppedEnergy (u (i+1)) - stoppedEnergy (u i) - stoppedEnergySlope (u i)*d i
  have hrQuad (i : ℕ) : r i ≤ (d i)^2/2 := by
    unfold r
    rw [hu]
    exact stoppedEnergy_remainder_quad _ _
  have hrLin (i : ℕ) : r i ≤ 2*|d i| := by
    unfold r
    rw [hu]
    exact stoppedEnergy_remainder_abs _ _
  have hSplit : stoppedEnergy (u τ) =
      ∑ i ∈ range τ,stoppedEnergySlope (u i)*d i + ∑ i ∈ range τ,r i := by
    rw [← sum_add_distrib]
    have h := stoppedEnergy_telescope u τ τ le_rfl
    rw [sum_range_prefix_indicator _ τ τ le_rfl,h₀,stoppedEnergy_zero,sub_zero] at h
    rw [h]
    apply sum_congr rfl
    intro i _
    dsimp only [r]
    ring
  rw [sum_range_prefix_indicator _ N τ hτ,hSplit]
  have hR : ∑ i ∈ range τ,r i ≤ b/2+2*J := by
    cases h : τ with
    | zero => simp only [sum_range_zero]; positivity
    | succ k =>
      have hk : k < stoppedEnergyFirstIndex N bad := by change k < τ; omega
      have hv : v k ≤ b := by
        have hGood := ((stoppedEnergyFirstIndex_gt N k bad).mp hk).2 k le_rfl
        exact le_of_not_gt (fun hlt => hGood (Or.inr hlt))
      have hQ : (∑ i ∈ range k,r i) ≤ v k/2 := by
        simpa only [v,sum_div] using (sum_le_sum (fun i _ => hrQuad i) :
          (∑ i ∈ range k,r i) ≤ ∑i∈range k,(d i)^2/2)
      rw [sum_range_succ]
      have hLast : r k ≤ 2*J :=
        (hrLin k).trans (mul_le_mul_of_nonneg_left (hd k (by omega)) (by norm_num))
      exact add_le_add (hQ.trans (div_le_div_of_nonneg_right hv (by norm_num))) hLast
  linarith only [hR]

/-- On any path whose terminal optional bracket stays below the bound, a
position crossing survives at the actual stopping index. -/
theorem stopped_energy_crossing (N : ℕ) (u d : ℕ → ℝ) (a b : ℝ)
    (hV : (∑ i ∈ range N,(d i)^2) ≤ b) (hCross : ∃ k ≤ N,a ≤ |u k|) :
    let v := fun k => ∑ i ∈ range k,(d i)^2
    let τ := stoppedEnergyFirstIndex N (fun k => a ≤ |u k| ∨ b < v k)
    a ≤ |u τ| := by
  classical
  intro v τ
  let bad (k : ℕ) := a ≤ |u k| ∨ b < v k
  have hτ : τ ≤ N := stoppedEnergyFirstIndex_le N bad
  obtain ⟨k,hk,hkCross⟩ := hCross
  by_cases h : τ < N
  · have hτBad : bad τ := stoppedEnergyFirstIndex_bad_of_lt N bad h
    have hτV : v τ ≤ b := by
      apply le_trans _ hV
      exact sum_le_sum_of_subset_of_nonneg (range_mono hτ) (fun i _ _ => sq_nonneg (d i))
    exact hτBad.resolve_right (not_lt_of_ge hτV)
  · have hτeq : τ = N := by omega
    by_cases hkN : k = N
    · simpa only [hτeq,hkN] using hkCross
    · have hkt : k < stoppedEnergyFirstIndex N bad := by change k < τ; omega
      exact False.elim (((stoppedEnergyFirstIndex_gt N k bad).mp hkt).2 k le_rfl (Or.inl hkCross))

end WP.Probability.SpineClassical
