import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.Mixed
import Papers.WP.Proof.Coefficients.V5SphereConvolutions.Convolution
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue
import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Boundary

/-! The unstable endpoint multiplier in the fixed-genus argument of Appendix U.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter Finset Real WP.V5.Stage1.CapProductTails WP.V5.Stage1.SphereCap
open scoped Topology BigOperators Classical

namespace WP.V5.FixedGenusConvolution

private theorem stable_powerTail_partial_sum (β : ℝ) (hβ : β = -(1/2:ℝ) ∨ 0 ≤ β) (n : ℕ) :
    ∑ j ∈ range (n + 1), powerTail β j ≤ 2 * powerTail (β + 1) n := by
  rcases hβ with rfl | hβ
  · have he : -(1/2:ℝ) + 1 = 1/2 := by norm_num
    rw [he]
    change _ ≤ 2 * ((n:ℝ)+1)^(1/2:ℝ)
    rw [← sqrt_eq_rpow]
    convert WP.Analysis.PainleveFiniteBulk.finite_inverse_sqrt_sum (n+1) using 1
    · apply sum_congr rfl
      intro j _
      rw [powerTail, rpow_neg (by positivity), ← sqrt_eq_rpow, one_div]
    · norm_num
  · calc
      _ ≤ ∑ _j ∈ range (n+1), powerTail β n := by
        apply sum_le_sum
        intro j hj
        have h : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
        exact rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ h) hβ
      _ = powerTail (β+1) n := by
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, powerTail]
        rw [rpow_add (by positivity),rpow_one,mul_comm]
      _ ≤ _ := le_mul_of_one_le_left (powerTail_pos _ _).le (by norm_num)

private theorem stable_endpoint_ratio_bound (β : ℝ) (j n : ℕ) (hj : 2*j ≤ n) :
    powerTail β (n-j) ≤ (2:ℝ)^(max 0 (-β)) * powerTail β n := by
  by_cases hb : β ≤ 0
  · rw [max_eq_right (neg_nonneg.mpr hb)]
    apply large_index_decay β hb
    rw [Nat.cast_sub (by omega : j ≤ n)]
    have h : (2:ℝ)*j ≤ n := by exact_mod_cast hj
    linarith
  · rw [max_eq_left (by linarith : -β ≤ 0), rpow_zero, one_mul]
    exact rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (Nat.sub_le n j)) (by linarith)

/-- At the critical radius, multiplication by a summable unstable WP factor
preserves a stable coefficient limit and multiplies it by the endpoint mass.
The exponent class includes the planar three-boundary stable series. -/
theorem stable_unstable_convolution_limit (β C D A : ℝ) (a b : ℕ → ℝ)
    (hβ : β = -(1/2:ℝ) ∨ 0 ≤ β) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ C * powerTail β n)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ D * powerTail (-3/2) n)
    (hlim : Tendsto (fun n => a n/powerTail β n) atTop (𝓝 A)) :
    Tendsto (fun n => (∑ j ∈ range (n+1), a j*b (n-j))/powerTail β n) atTop
      (𝓝 (A * ∑'j, b j)) := by
  have hs : Summable b := ((powerTail_summable (-3/2) (by norm_num)).mul_left D).of_nonneg_of_le
    (fun j => (hb j).1) (fun j => (hb j).2)
  let K := (2:ℝ)^(max 0 (-β)) * C
  have hK : 0 ≤ K := mul_nonneg (rpow_nonneg (by norm_num) _) hC
  have hl := tendsto_tsum_of_dominated_convergence (hs.mul_left K)
    (endpointTerm_limit false β A b a hlim)
    (Eventually.of_forall (fun n j => show ‖endpointTerm false b a β n j‖ ≤ K*b j from by
      by_cases hj : 2*j ≤ n
      · rw [endpointTerm, ite_eq_left (show lowerCondition false n j from hj)]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hb j).1 (ha _).1) (powerTail_pos _ _).le)]
        apply (div_le_iff₀ (powerTail_pos β n)).mpr
        have h := (ha (n-j)).2.trans (mul_le_mul_of_nonneg_left (stable_endpoint_ratio_bound β j n hj) hC)
        convert mul_le_mul_of_nonneg_left h (hb j).1 using 1
        dsimp only [K]
        ring
      · rw [endpointTerm, ite_eq_right (show ¬lowerCondition false n j from hj),norm_zero]
        exact mul_nonneg hK (hb j).1))
  have hrb (n : ℕ) : 0 ≤ ∑'j, endpointTerm true a b β n j := by
    apply tsum_nonneg
    intro j
    unfold endpointTerm
    split_ifs
    · exact div_nonneg (mul_nonneg (ha j).1 (hb _).1) (powerTail_pos _ _).le
    · exact le_rfl
  have hru (n : ℕ) : ∑'j, endpointTerm true a b β n j ≤
      (2 * C * D * (2:ℝ)^(3/2:ℝ)) * powerTail (-1/2) n := by
    rw [endpointTerm_finite]
    calc
      _ ≤ ∑ j ∈ range (n+1), (C * D * (2:ℝ)^(3/2:ℝ) * powerTail (-3/2) n / powerTail β n) * powerTail β j := by
        apply sum_le_sum
        intro j hj
        unfold endpointTerm lowerCondition
        split_ifs with h
        · have hjn : j ≤ n := by simpa only [mem_range,Nat.lt_succ_iff] using hj
          have hhalf : ((n:ℝ)+1)/2 ≤ ((n-j:ℕ):ℝ)+1 := by
            rw [Nat.cast_sub hjn]
            have hh : (2:ℝ)*j ≤ n := by exact_mod_cast (Nat.le_of_lt h)
            linarith
          have hb' := (hb (n-j)).2.trans (mul_le_mul_of_nonneg_left
            (large_index_decay (-3/2) (by norm_num) n (n-j) hhalf) hD)
          have he : -(-(3:ℝ)/2) = 3/2 := by ring
          rw [he] at hb'
          have hu := mul_le_mul (ha j).2 hb' (hb _).1 (mul_nonneg hC (powerTail_pos _ _).le)
          apply (div_le_iff₀ (powerTail_pos β n)).mpr
          convert hu using 1
          field_simp [(powerTail_pos β n).ne']
        · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD)
            (rpow_nonneg (by norm_num) _)) (powerTail_pos _ _).le) (powerTail_pos _ _).le)
            (powerTail_pos _ _).le
      _ ≤ (C * D * (2:ℝ)^(3/2:ℝ) * powerTail (-3/2) n / powerTail β n) * (2 * powerTail (β+1) n) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left (stable_powerTail_partial_sum β hβ n)
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hD)
          (rpow_nonneg (by norm_num) _)) (powerTail_pos _ _).le) (powerTail_pos _ _).le
      _ = _ := by
        simp only [powerTail]
        rw [rpow_add (by positivity) β, rpow_one]
        have he : -(3:ℝ)/2+1 = -1/2 := by norm_num
        rw [←he,rpow_add (by positivity),rpow_one]
        field_simp [(powerTail_pos β n).ne']
  have hpower : Tendsto (powerTail (-1/2)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-1/2:ℝ)) atTop (𝓝 0)
    rw [show (-1:ℝ)/2 = -(1/2) by ring]
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
        (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1:ℝ) tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n => ∑'j, endpointTerm true a b β n j) atTop (𝓝 0) :=
    squeeze_zero hrb hru (by simpa only [mul_zero] using hpower.const_mul (2 * C * D * (2:ℝ)^(3/2:ℝ)))
  have hc := hr.add hl
  rw [zero_add, tsum_mul_right, mul_comm (∑'j, b j)] at hc
  apply hc.congr
  intro n
  calc
    _ = (∑ j ∈ range (n+1), b j*a (n-j))/powerTail β n := by
      rw [convolution_exact_halves b a β n, add_comm]
    _ = _ := by
      congr 1
      rw [← sum_range_reflect (fun j => b j*a (n-j)) (n+1)]
      apply sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
      rw [Nat.add_sub_cancel_right, Nat.sub_sub_self hjn, mul_comm]

open WP WP.External WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.BoundaryGraph
  WP.V5.Stage1.ActualBoundaryGraph WP.V5.FixedGenusParent

universe u v

/-- The original positive-boundary stable WP series times any finite family
of actual one- or two-boundary planar caps. The stable series can itself
be planar. Each fixed physical length vector in the box has the exact
endpoint multiplier, using the common fixed-genus constant. -/
theorem actual_single_stable_cap_endpoint_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hstable : Stable g p) (hp : 1 ≤ p)
    (b : ℕ) (q : Fin b → ℕ) (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : Fin p → ℝ) (K : ∀ i, Fin (q i) → ℝ),
      (∀ i, L i ∈ Set.Icc (0:ℝ) L₀) → (∀ i j, K i j ∈ Set.Icc (0:ℝ) L₀) →
      Tendsto (fun n : ℕ =>
        PowerSeries.coeff n (boundarySeries P G g p L * capProductSeries P G b q K) * xCritical^n /
          powerTail ((5*(g:ℝ)-5)/2+p-1) n) atTop
        (𝓝 (((∏ i, boundaryFactor y₀ (L i)) * (B/xCritical^p)) * capProductValue P G b q K xCritical)) := by
  obtain ⟨B,hB,hcoef⟩ := numerical_all_markings_common_constant P G g
  obtain ⟨C,hC,hmajor⟩ := bounded_boundary_critical_coefficients P G g p hp L₀ hL₀
  obtain ⟨D,hD,hcap⟩ := cap_product_real_majorant P G b q hq hq2 L₀ hL₀
  refine ⟨B,hB,?_⟩
  intro L K hL hK
  let β := (5*(g:ℝ)-5)/2+p-1
  let a := fun n : ℕ => boundaryCoefficient P G g p L n * xCritical^n
  let d := fun n : ℕ => PowerSeries.coeff n (capProductSeries P G b q K) * xCritical^n
  have hbclass : β = -(1/2:ℝ) ∨ 0 ≤ β := by
    rcases actual_stable_exponent_class g p hstable hp with h | h
    · left
      dsimp only [β]
      linarith
    · right
      dsimp only [β]
      linarith
  have hratio := (actual_fixed_genus_boundary_ratio_uniform P G g p hp L₀ hL₀).tendsto_at (x := L) hL
  have hlim : Tendsto (fun n => a n / powerTail β n) atTop
      (𝓝 ((∏ i, boundaryFactor y₀ (L i)) * (B/xCritical^p))) := by
    have hprod := hratio.mul (hcoef p)
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hs : Stable g (p+n) := by unfold Stable; omega
    have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (p+n) hs (by omega)
    have hne : realCoeff (iteratedDeriv p (Phi P g)) n ≠ 0 := by
      rw [cusp_coefficient_geometric P G g p n hs]
      exact (div_pos hv (by positivity)).ne'
    change _ = boundaryCoefficient P G g p L n * xCritical^n / powerTail β n
    simp only [powerTail, β, Real.rpow_eq_pow]
    field_simp [hne]
  have hh := stable_unstable_convolution_limit β C D _ a d hbclass hC.le hD.le
    (by simpa only [a,powerTail,β,Real.rpow_eq_pow] using hmajor L hL)
    (hcap K hK xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩) hlim
  apply hh.congr
  intro n
  rw [critical_coeff_mul]
  simp only [a,d,β,boundarySeries,PowerSeries.coeff_mk]

end WP.V5.FixedGenusConvolution
