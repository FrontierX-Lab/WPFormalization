import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningHeadDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.FiniteCoefficientPositivity
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SpherePositiveBounds
import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.HalfLimit

/-! The fixed-size BC first-angle density in (O.1) is bounded uniformly in
size. The original child coefficients and the original denominator are
used on the same actual finite cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped ENNReal Classical Topology BigOperators

namespace WP.V5.Brownian.BC.OpeningHead
open WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.BC.CriticalNormalization
open WP.V5.DenseGeometry.SphereVolume WP.V5.Stage1.CapProductTails WP.V5.SphereCap

private def weightedCoefficient (N : ℕ) (θ : ℝ) := xiCrit^N*(treeCoefficient N θ).toReal

private def decay (N : ℕ) := powerTail (-3/2) N

private theorem decay_pos (N : ℕ) : 0 < decay N := powerTail_pos _ _

private theorem weightedCoefficient_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ weightedCoefficient N θ :=
  mul_nonneg (pow_nonneg criticalXi_native_pos.le _) ENNReal.toReal_nonneg

private theorem weightedCoefficient_pos (N : ℕ) (hN : 0 < N) : 0 < weightedCoefficient N 0 := by
  have h := actual_coefficient_finite_positive 0 ⟨le_rfl,Real.pi_pos⟩ N hN
  exact mul_pos (pow_pos criticalXi_native_pos _) (ENNReal.toReal_pos h.1.ne' h.2.ne)

private theorem weightedCoefficient_bounds :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ N : ℕ, 0 < N → a*decay N ≤ weightedCoefficient N 0) ∧
      (∀ j : ℕ, ∀ θ : ℝ, 0 ≤ θ → weightedCoefficient j θ ≤ A*decay j) := by
  let w (N : ℕ) := (N:ℝ)^(-3/2:ℝ)
  have hw (N : ℕ) (hN : 0 < N) : 0 < w N :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have h0 := actual_tree_coefficient_limit 0 ⟨le_rfl,Real.pi_pos⟩
  have hH : H 0 = 1 := by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
  simp only [hH,one_mul] at h0
  have hR : Tendsto (fun N => weightedCoefficient N 0 / w N) atTop (𝓝 coefficientConstant) := by
    have hm := h0.const_mul coefficientConstant
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    change coefficientConstant*(weightedCoefficient N 0/(coefficientConstant*w N)) =
      weightedCoefficient N 0/w N
    field_simp [coefficientConstant_positive.ne',(hw N hN).ne']
  obtain ⟨a,D,ha,hD,hBounds⟩ := positive_sequence_bounds
    (fun N => weightedCoefficient (N+1) 0 / w (N+1)) coefficientConstant coefficientConstant_positive
    (fun N => div_pos (weightedCoefficient_pos _ (by omega)) (hw _ (by omega)))
    (hR.comp (tendsto_add_atTop_nat 1))
  have hW (N : ℕ) (hN : 0 < N) :
      a*w N ≤ weightedCoefficient N 0 ∧ weightedCoefficient N 0 ≤ D*w N := by
    obtain ⟨hlo,hhi⟩ := hBounds (N-1)
    rw [show N-1+1=N by omega] at hlo hhi
    exact ⟨(le_div_iff₀ (hw N hN)).mp hlo,(div_le_iff₀ (hw N hN)).mp hhi⟩
  refine ⟨a,4*D,ha,by positivity,?_,?_⟩
  · intro N hN
    have hd : decay N ≤ w N := by
      unfold decay powerTail w
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hN) (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hd ha.le).trans (hW N hN).1
  · intro j θ hθ
    have hmono : weightedCoefficient j θ ≤ weightedCoefficient j 0 :=
      mul_le_mul_of_nonneg_left (actual_treeCoefficient_real_incoming_le j 0 θ le_rfl hθ)
        (pow_nonneg criticalXi_native_pos.le _)
    apply hmono.trans
    by_cases hj : j = 0
    · subst j
      have hz : treeCoefficient 0 0 = 0 := by
        rw [←actual_treeCoefficient_dictionary,WP.V5.BC.treeCoefficient_zero]
      simp only [weightedCoefficient,hz,ENNReal.toReal_zero,mul_zero]
      exact mul_nonneg (by positivity) (decay_pos 0).le
    · have sj : w j ≤ 4*decay j := by
        have h := leaf_shift_power_bound (j+1) (by omega)
        simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, w, decay, powerTail] using h
      exact (hW j (by omega)).2.trans ((mul_le_mul_of_nonneg_left sj hD.le).trans_eq (by ring))

private theorem weighted_convolution_bound (A : ℝ) (hA : 0 < A)
    (hb : ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ θ → weightedCoefficient n θ ≤ A*decay n) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (p : Pair), 0 ≤ p.1 → 0 ≤ p.2 →
      (∑ j ∈ Finset.range (N+1),weightedCoefficient j p.1 * weightedCoefficient (N-j) p.2) ≤
        K*decay N := by
  let U := (2:ℝ)^(-(-3/2:ℝ))
  have hU : 0 < U := Real.rpow_pos_of_pos (by norm_num) _
  let D := ∑' j : ℕ, decay j
  have hD : 0 ≤ D := tsum_nonneg (fun j => (decay_pos j).le)
  have hdecay : Summable decay := powerTail_summable _ (by norm_num)
  refine ⟨2*(A^2*U)*(D+1), by positivity, ?_⟩
  intro N p hp₁ hp₂
  let F (j : ℕ) := weightedCoefficient j p.1 * weightedCoefficient (N-j) p.2
  let K := A^2*U
  have hKD : 0 ≤ K*decay N := mul_nonneg (mul_nonneg (sq_nonneg A) hU.le) (decay_pos N).le
  have hj (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
      F j ≤ K*decay N*(decay j+decay (N-j)) := by
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    have hJ : ((N:ℝ)+1)/2 ≤ (j:ℝ)+1 ∨ ((N:ℝ)+1)/2 ≤ ((N-j:ℕ):ℝ)+1 := by
      rw [Nat.cast_sub hjN]
      by_contra! h
      linarith only [h.1,h.2]
    have hprod : F j ≤ (A*decay j)*(A*decay (N-j)) :=
      mul_le_mul (hb j _ hp₁) (hb (N-j) _ hp₂)
        (weightedCoefficient_nonneg _ _) (mul_nonneg hA.le (decay_pos _).le)
    rcases hJ with h | h
    · have hB : decay j ≤ U*decay N := by
        exact large_index_decay (-3/2) (by norm_num) N j h
      apply hprod.trans
      calc
        _ ≤ (A*(U*decay N))*(A*decay (N-j)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hA.le) (mul_nonneg hA.le (decay_pos _).le)
        _ = K*decay N*decay (N-j) := by dsimp only [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (decay_pos _).le) hKD
    · have hB : decay (N-j) ≤ U*decay N := by
        exact large_index_decay (-3/2) (by norm_num) N (N-j) h
      apply hprod.trans
      calc
        _ ≤ (A*decay j)*(A*(U*decay N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hA.le) (mul_nonneg hA.le (decay_pos _).le)
        _ = K*decay N*decay j := by dsimp only [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (decay_pos _).le) hKD
  calc
    _ = ∑ j ∈ Finset.range (N+1), F j := rfl
    _ ≤ ∑ j ∈ Finset.range (N+1), K*decay N*(decay j+decay (N-j)) := Finset.sum_le_sum hj
    _ = K*decay N*(2*∑ j ∈ Finset.range (N+1), decay j) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib]
      have hr : (∑ j ∈ Finset.range (N+1), decay (N-j)) =
          ∑ j ∈ Finset.range (N+1), decay j := by
        simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect decay (N+1)
      rw [hr,two_mul]
    _ ≤ K*decay N*(2*(D+1)) := by
      apply mul_le_mul_of_nonneg_left _ hKD
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (hdecay.sum_le_tsum _ (fun j _ => (decay_pos j).le)).trans
      simp only [D,le_add_iff_nonneg_right,zero_le_one]
    _ = _ := by dsimp only [K]; ring

/-- Uniform boundedness of the original finite angular density on the first
quadrant, for all original sizes with a cubic vertex at the root. -/
theorem openingHeadDensity_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ p : Pair, 0 ≤ p.1 → 0 ≤ p.2 →
      openingHeadDensity N p ≤ ENNReal.ofReal C := by
  obtain ⟨a,A,ha,hA,hlower,hupper⟩ := weightedCoefficient_bounds
  obtain ⟨K,hK,hB⟩ := weighted_convolution_bound A hA hupper
  refine ⟨K/a,by positivity,?_⟩
  intro N hN p hp₁ hp₂
  by_cases hs : 0 < p.1+p.2 ∧ p.1+p.2 < Real.pi
  · rw [openingHeadDensity_apply,ite_eq_left hs]
    have hC := actual_coefficient_finite_positive 0 ⟨le_rfl,Real.pi_pos⟩ N (by omega)
    have hterm (j : ℕ) : treeCoefficient j p.1 * treeCoefficient (N-j) p.2 ≠ ⊤ :=
      ENNReal.mul_ne_top (actual_treeCoefficient_finite _ _) (actual_treeCoefficient_finite _ _)
    have hFin : (treeCoefficient N 0)⁻¹ *
        (∑ j ∈ Finset.range (N+1),treeCoefficient j p.1*treeCoefficient (N-j) p.2) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hC.1.ne')
      (ENNReal.sum_ne_top.mpr (fun j _ => hterm j))
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_sum (fun j _ => hterm j)]
    simp only [ENNReal.toReal_mul]
    have hScale : (∑ j ∈ Finset.range (N+1), weightedCoefficient j p.1 *
        weightedCoefficient (N-j) p.2) = xiCrit^N *
          (∑ j ∈ Finset.range (N+1), (treeCoefficient j p.1).toReal *
            (treeCoefficient (N-j) p.2).toReal) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hJ := Finset.mem_range.mp hj
      unfold weightedCoefficient
      have hPow : xiCrit^N = xiCrit^j * xiCrit^(N-j) := by
        rw [←pow_add]
        congr 1
        omega
      rw [hPow]
      ring
    have hRatio : (treeCoefficient N 0).toReal⁻¹ *
        (∑ j ∈ Finset.range (N+1), (treeCoefficient j p.1).toReal *
          (treeCoefficient (N-j) p.2).toReal) =
        (∑ j ∈ Finset.range (N+1), weightedCoefficient j p.1 * weightedCoefficient (N-j) p.2) /
            weightedCoefficient N 0 := by
      rw [hScale,weightedCoefficient]
      field_simp [pow_ne_zero _ criticalXi_native_pos.ne',(ENNReal.toReal_pos hC.1.ne' hC.2.ne).ne']
    rw [hRatio]
    apply (div_le_iff₀ (weightedCoefficient_pos N (by omega))).mpr
    calc
      _ ≤ K*decay N := hB N p hp₁ hp₂
      _ = (K/a)*(a*decay N) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower N (by omega)) (by positivity)
  · rw [openingHeadDensity_apply,ite_eq_right hs]
    exact bot_le

end WP.V5.Brownian.BC.OpeningHead
