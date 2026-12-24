import Papers.WP.Proof.Coefficients.V5CapProductTails.Decay
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Field

/-! OWN endpoint convolution: both summable tails contribute, including
zero leading constants. Midpoint splitting supplies a genuine fixed-index
summable majorant, not a coefficientwise conclusion inferred from real-axis
power-series bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.SphereCap
open Filter Finset WP.V5.Stage1.CapProductTails
open scoped _root_.Topology BigOperators Classical

theorem shifted_powerTail_ratio (β : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => powerTail β (n-k)/powerTail β n) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => (k:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right (atTop:Filter ℕ) (1:ℝ) tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (((n-k:ℕ):ℝ)+1)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => 1-(k:ℝ)/((n:ℝ)+1)) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub hd
    simp only [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Nat.cast_sub hn]
    field_simp
    ring
  have hp := (show ContinuousAt (fun x : ℝ => x^β) 1 by exact Real.continuousAt_rpow_const 1 β (Or.inl (by norm_num))).tendsto.comp hr
  simp only [Real.one_rpow] at hp
  apply hp.congr
  intro n
  dsimp only [Function.comp_apply]
  rw [powerTail,powerTail,Real.div_rpow (by positivity) (by positivity)]

abbrev lowerCondition : Bool → ℕ → ℕ → Prop
  | false,n,k => 2*k≤n
  | true,n,k => 2*k<n

def endpointTerm (strict : Bool) (a b : ℕ→ℝ) (β : ℝ) (n k : ℕ) : ℝ :=
  if lowerCondition strict n k then a k*b (n-k)/powerTail β n else 0

theorem endpointTerm_finite (strict : Bool) (a b : ℕ→ℝ) (β : ℝ) (n : ℕ) :
    (∑'k : ℕ,endpointTerm strict a b β n k)=∑k∈range (n+1),endpointTerm strict a b β n k := by
  apply tsum_eq_sum
  intro k hk
  simp only [mem_range] at hk
  have hnk : n<k := by omega
  unfold endpointTerm
  apply ite_eq_right
  cases strict <;> dsimp only [lowerCondition] <;> omega

theorem endpointTerm_bound (strict : Bool) (β : ℝ) (hβ : β < -1)
    (a b : ℕ→ℝ) (Cb : ℝ) (hCb : 0 ≤ Cb)
    (ha : ∀k,0 ≤ a k) (hb : ∀k,0 ≤ b k ∧ b k ≤ Cb*powerTail β k)
    (n k : ℕ) :
    ‖endpointTerm strict a b β n k‖ ≤ ((2:ℝ)^(-β)*Cb)*a k := by
  unfold endpointTerm
  by_cases hk : lowerCondition strict n k
  · rw [ite_eq_left hk]
    have hkn : 2*k≤n := by cases strict <;> dsimp only [lowerCondition] at hk <;> omega
    have hw := large_index_decay β (by linarith) n (n-k) (by
      rw [Nat.cast_sub (by omega : k≤n)]
      have hkr : 2*(k:ℝ)≤n := by exact_mod_cast hkn
      linarith)
    have hval : 0 ≤ a k*b (n-k)/powerTail β n :=
      div_nonneg (mul_nonneg (ha k) (hb _).1) (powerTail_pos β n).le
    rw [Real.norm_eq_abs,abs_of_nonneg hval]
    apply (div_le_iff₀ (powerTail_pos β n)).mpr
    have hh := mul_le_mul_of_nonneg_left ((hb (n-k)).2.trans
      (mul_le_mul_of_nonneg_left hw hCb)) (ha k)
    convert hh using 1; ring
  · rw [ite_eq_right hk,norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le hCb) (ha k)

theorem endpointTerm_limit (strict : Bool) (β B : ℝ) (a b : ℕ→ℝ)
    (hb : Tendsto (fun n => b n/powerTail β n) atTop (𝓝 B)) (k : ℕ) :
    Tendsto (fun n => endpointTerm strict a b β n k) atTop (𝓝 (a k*B)) := by
  have ht := ((hb.comp (tendsto_sub_atTop_nat k)).mul (shifted_powerTail_ratio β k)).const_mul (a k)
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
  have hc : lowerCondition strict n k := by cases strict <;> dsimp only [lowerCondition] <;> omega
  rw [endpointTerm,ite_eq_left hc]
  dsimp only [Function.comp_apply]
  have hw := (powerTail_pos β (n-k)).ne'
  field_simp

theorem convolution_exact_halves (a b : ℕ→ℝ) (β : ℝ) (n : ℕ) :
    (∑k∈range (n+1),a k*b (n-k))/powerTail β n =
      (∑'k : ℕ,endpointTerm false a b β n k)+(∑'k : ℕ,endpointTerm true b a β n k) := by
  rw [endpointTerm_finite,endpointTerm_finite]
  have hr : (∑k∈range (n+1),endpointTerm true b a β n (n-k))=
      ∑k∈range (n+1),endpointTerm true b a β n k := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (endpointTerm true b a β n) (n+1)
  rw [← hr,←sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k≤n := by have h := mem_range.mp hk;omega
  have hsub : n-(n-k)=k := Nat.sub_sub_self hkn
  dsimp only [endpointTerm,lowerCondition]
  rw [hsub]
  by_cases h : 2*k≤n
  · rw [ite_eq_left h,ite_eq_right (by omega : ¬2*(n-k)<n),add_zero]
  · rw [ite_eq_right h,ite_eq_left (by omega : 2*(n-k)<n),zero_add]
    ring

/-- The literal convolution asymptotic with both endpoint contributions.
No power-series evaluation or asymptotic result is an input field. -/
theorem convolution_tail_limit (β : ℝ) (hβ : β < -1)
    (a b : ℕ→ℝ) (Ca Cb A B : ℝ) (hCa : 0 < Ca) (hCb : 0 < Cb)
    (ha : ∀k,0 ≤ a k ∧ a k ≤ Ca*powerTail β k)
    (hb : ∀k,0 ≤ b k ∧ b k ≤ Cb*powerTail β k)
    (hta : Tendsto (fun n => a n/powerTail β n) atTop (𝓝 A))
    (htb : Tendsto (fun n => b n/powerTail β n) atTop (𝓝 B)) :
    Tendsto (fun n => (∑k∈range (n+1),a k*b (n-k))/powerTail β n) atTop
      (𝓝 (A*(∑'k,b k)+B*(∑'k,a k))) := by
  have hsa : Summable a := (powerTail_summable β hβ).mul_left Ca |>.of_nonneg_of_le
    (fun k => (ha k).1) (fun k => (ha k).2)
  have hsb : Summable b := (powerTail_summable β hβ).mul_left Cb |>.of_nonneg_of_le
    (fun k => (hb k).1) (fun k => (hb k).2)
  have hl := tendsto_tsum_of_dominated_convergence (hsa.mul_left ((2:ℝ)^(-β)*Cb))
    (endpointTerm_limit false β B a b htb)
    (Eventually.of_forall (fun n k => endpointTerm_bound false β hβ a b Cb hCb.le (fun k => (ha k).1) hb n k))
  have hr := tendsto_tsum_of_dominated_convergence (hsb.mul_left ((2:ℝ)^(-β)*Ca))
    (endpointTerm_limit true β A b a hta)
    (Eventually.of_forall (fun n k => endpointTerm_bound true β hβ b a Ca hCa.le (fun k => (hb k).1) ha n k))
  simp only [tsum_mul_right] at hl hr
  have ht := hl.add hr
  have he : (∑'k,a k)*B+(∑'k,b k)*A=A*(∑'k,b k)+B*(∑'k,a k) := by ring
  rw [he] at ht
  exact ht.congr (fun n => (convolution_exact_halves a b β n).symm)
end WP.V5.Stage1.SphereCap
