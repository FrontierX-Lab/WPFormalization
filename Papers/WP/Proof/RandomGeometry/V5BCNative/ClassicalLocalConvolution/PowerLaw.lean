import Mathlib

/-! The fixed-size local convolution used in (Y.9). Splitting at the
two half-intervals permits dominated convergence against the two genuine
summable lattice laws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.ClassicalLocalConvolution

open Filter Set Real
open scoped Topology

private theorem power_tail_global_bound (f : ℕ → ℝ) (p L : ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n/(n:ℝ)^p) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → f n ≤ C*(n:ℝ)^p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 (L+1) (lt_add_one _))
  let F (n : ℕ) := f n/(n:ℝ)^p
  let C := max (max 1 (L+1)) (∑ n ∈ Finset.range (N+1), F n)
  have h₀ (n : ℕ) : 0 ≤ F n := div_nonneg (hf n) (rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨C,zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro n hn
  have hP : 0 < (n:ℝ)^p := rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  apply (div_le_iff₀ hP).mp
  change F n ≤ C
  by_cases h : N ≤ n
  · exact (hN n h).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (Finset.single_le_sum (fun i _ => h₀ i) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

private theorem fixed_offset_power_ratio (g : ℕ → ℝ) (p B : ℝ) (k : ℕ)
    (h : Tendsto (fun n => g n/(n:ℝ)^p) atTop (𝓝 B)) :
    Tendsto (fun n => g (n-k)/(n:ℝ)^p) atTop (𝓝 B) := by
  have h₀ : Tendsto (fun n : ℕ => n-k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+k)] with n hn
    omega
  have hR : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ => (k:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hQ := (tendsto_const_nhds (x:=1)).sub ht
    rw [sub_zero] at hQ
    refine hQ.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change 1-(k:ℝ)/(n:ℝ) = ((n-k:ℕ):ℝ)/(n:ℝ)
    rw [Nat.cast_sub (by omega),sub_div,div_self hn']
  have hT := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hR
  have h' := (h.comp h₀).mul hT
  rw [one_rpow,mul_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hm : 0 < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  change (g (n-k)/((n-k:ℕ):ℝ)^p)*(((n-k:ℕ):ℝ)/(n:ℝ))^p = g (n-k)/(n:ℝ)^p
  rw [div_rpow hm.le (Nat.cast_nonneg _)]
  field_simp [(rpow_pos_of_pos hm p).ne']

private theorem power_tail_half_sum_limit (f g : ℕ → ℝ) (p B : ℝ) (hp : p < 0)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hfI : Summable f) (hfSum : ∑' n, f n = 1)
    (hgL : Tendsto (fun n => g n/(n:ℝ)^p) atTop (𝓝 B))
    (keep : ℕ → ℕ → Prop) [DecidableRel keep]
    (hkeep : ∀ n k, keep n k → 2*k ≤ n) (hEventually : ∀ k, ∀ᶠ n in atTop, keep n k) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, if keep n k then f k*(g (n-k)/(n:ℝ)^p) else 0)
      atTop (𝓝 B) := by
  obtain ⟨C,hC,hBound⟩ := power_tail_global_bound g p B hg hgL
  have hTerm (k : ℕ) : Tendsto (fun n => if keep n k then f k*(g (n-k)/(n:ℝ)^p) else 0)
      atTop (𝓝 (f k*B)) := by
    refine ((fixed_offset_power_ratio g p B k hgL).const_mul (f k)).congr' ?_
    filter_upwards [hEventually k] with n hn
    exact (ite_eq_left hn).symm
  have hDom : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖(if keep n k then f k*(g (n-k)/(n:ℝ)^p) else 0)‖ ≤ (C*((1/2:ℝ)^p))*f k := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn k
    by_cases hk : keep n k
    · rw [ite_eq_left hk,Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (hf k) (div_nonneg (hg _) (rpow_nonneg (Nat.cast_nonneg _) _)))]
      have h₂ : 2*k ≤ n := hkeep _ _ hk
      have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
      have hm : 0 < n-k := by omega
      have hHalf : (n:ℝ)/2 ≤ ((n-k:ℕ):ℝ) := by
        have he : (2:ℝ)*(k:ℝ) ≤ (n:ℝ) := by exact_mod_cast h₂
        rw [Nat.cast_sub (by omega)]
        linarith only [he]
      have hComp := rpow_le_rpow_of_nonpos (half_pos hN) hHalf hp.le
      have hPow : (n:ℝ)^p ≠ 0 := (rpow_pos_of_pos hN _).ne'
      calc
        _ ≤ f k*(C*((n:ℝ)/2)^p/(n:ℝ)^p) := by
          apply mul_le_mul_of_nonneg_left ?_ (hf k)
          exact div_le_div_of_nonneg_right ((hBound _ hm).trans (mul_le_mul_of_nonneg_left hComp hC.le))
            (rpow_nonneg hN.le _)
        _ = _ := by
          conv_lhs => rw [show (n:ℝ)/2 = (n:ℝ)*(1/2) by ring,
            mul_rpow hN.le (by norm_num : (0:ℝ) ≤ 1/2)]
          field_simp [hPow]
    · rw [ite_eq_right hk,norm_zero]
      exact mul_nonneg (mul_nonneg hC.le (rpow_nonneg (by norm_num) _)) (hf k)
  have h := tendsto_tsum_of_dominated_convergence (hfI.mul_left (C*((1/2:ℝ)^p))) hTerm hDom
  rw [tsum_mul_right,hfSum,one_mul] at h
  exact h

/-- The local convolution of two probability masses with a common negative
power denominator has the sum of the two limiting coefficients. -/
theorem normalized_power_lattice_convolution (f g : ℕ → ℝ) (p A B : ℝ) (hp : p < 0)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hfI : Summable f) (hgI : Summable g)
    (hfSum : ∑' n, f n = 1) (hgSum : ∑' n, g n = 1)
    (hfL : Tendsto (fun n => f n/(n:ℝ)^p) atTop (𝓝 A))
    (hgL : Tendsto (fun n => g n/(n:ℝ)^p) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n+1), f k*g (n-k))/(n:ℝ)^p) atTop (𝓝 (A+B)) := by
  have hL := power_tail_half_sum_limit f g p B hp hf hg hfI hfSum hgL (fun n k => 2*k ≤ n)
    (fun _ _ h => h) (fun k => eventually_ge_atTop (2*k))
  have hR := power_tail_half_sum_limit g f p A hp hg hf hgI hgSum hfL (fun n k => 2*k < n)
    (fun _ _ h => h.le) (fun k => eventually_gt_atTop (2*k))
  have h := hL.add hR
  rw [add_comm B A] at h
  apply h.congr
  intro n
  classical
  let s₁ := (Finset.range (n+1)).filter (fun k => 2*k ≤ n)
  let s₂ := (Finset.range (n+1)).filter (fun k => n < 2*k)
  let s₃ := (Finset.range (n+1)).filter (fun k => 2*k < n)
  have hUnion : s₁ ∪ s₂ = Finset.range (n+1) := by
    ext k
    simp only [s₁,s₂,Finset.mem_union,Finset.mem_filter,Finset.mem_range]
    omega
  have hDis : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (not_lt_of_ge (Finset.mem_filter.mp h₁).2) (Finset.mem_filter.mp h₂).2
  have hL' : (∑' k : ℕ, if 2*k ≤ n then f k*(g (n-k)/(n:ℝ)^p) else 0) =
      ∑ k ∈ s₁, f k*(g (n-k)/(n:ℝ)^p) := by
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun k hk => ite_eq_right (by
      simp only [Finset.mem_range] at hk
      omega)),← Finset.sum_filter]
  have hR' : (∑' k : ℕ, if 2*k < n then g k*(f (n-k)/(n:ℝ)^p) else 0) =
      ∑ k ∈ s₃, g k*(f (n-k)/(n:ℝ)^p) := by
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun k hk => ite_eq_right (by
      simp only [Finset.mem_range] at hk
      omega)),← Finset.sum_filter]
  have hReflect : (∑ k ∈ s₃, g k*(f (n-k)/(n:ℝ)^p)) =
      ∑ k ∈ s₂, f k*(g (n-k)/(n:ℝ)^p) := by
    apply Finset.sum_bij (fun k _ => n-k)
    · intro k hk
      simp only [s₂,s₃,Finset.mem_filter,Finset.mem_range] at hk ⊢
      omega
    · intro k₁ h₁ k₂ h₂ e
      simp only [s₃,Finset.mem_filter,Finset.mem_range] at h₁ h₂
      omega
    · intro k hk
      simp only [s₂,Finset.mem_filter,Finset.mem_range] at hk
      refine ⟨n-k,?_,?_⟩
      · simp only [s₃,Finset.mem_filter,Finset.mem_range]
        omega
      · omega
    · intro k hk
      have hK : k ≤ n := by simp only [s₃,Finset.mem_filter,Finset.mem_range] at hk; omega
      rw [Nat.sub_sub_self hK]
      ring
  change ((∑' k : ℕ, if 2*k ≤ n then f k*(g (n-k)/(n:ℝ)^p) else 0) +
      (∑' k : ℕ, if 2*k < n then g k*(f (n-k)/(n:ℝ)^p) else 0)) = _
  rw [hL',hR',hReflect,← Finset.sum_union hDis,hUnion,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end WP.V5.ClassicalLocalConvolution
