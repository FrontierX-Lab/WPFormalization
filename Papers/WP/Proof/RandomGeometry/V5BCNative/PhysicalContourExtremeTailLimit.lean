import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRankWeights
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! The maximum one-sided run is small on the original fixed-size law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC
open CoefficientRoot

/-- The original critical angular law has the correct polynomial
lower bound for its exact fixed-size conditioning atom. -/
theorem original_critical_size_atom_lower_three_halves :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*(N:ℝ)^(-3/2:ℝ) ≤ (criticalTreeMeasure 0).real {t : FiniteTree | t.1.numLeaves = N} := by
  let d := H 0*coefficientConstant
  have hd : 0 < d := by
    dsimp [d]
    have hH : H 0 = 1 := by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
    rw [hH,one_mul]
    unfold coefficientConstant
    exact div_pos WP.firstJ0Zero_pos (by positivity)
  have hF := criticalF_native_pos 0 ⟨le_rfl,Real.pi_pos.le⟩
  refine ⟨d/(2*Fcrit 0),by positivity,?_⟩
  have hl := actual_tree_coefficient_limit 0 ⟨le_rfl,Real.pi_pos⟩
  have hHalf : ∀ᶠ n : ℕ in atTop,
      (1/2:ℝ) < xiCrit^n*(treeCoefficient n 0).toReal/(d*(n:ℝ)^(-3/2:ℝ)) :=
    (tendsto_order.1 hl).1 _ (by norm_num)
  filter_upwards [hHalf,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  have hnP : (0:ℝ) < n := Nat.cast_pos.mpr hn₀
  have hA := (lt_div_iff₀ (mul_pos hd (Real.rpow_pos_of_pos hnP _))).mp hn
  rw [criticalTreeMeasure_real_nonrootSize]
  apply (le_div_iff₀ hF).mpr
  calc
    _ = (1/2:ℝ)*(d*(n:ℝ)^(-3/2:ℝ)) := by field_simp
    _ ≤ _ := hA.le

private theorem original_critical_size_atom_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c/(N:ℝ)^2 ≤ (criticalTreeMeasure 0).real {t : FiniteTree | t.1.numLeaves = N} := by
  obtain ⟨c,hc,h⟩ := original_critical_size_atom_lower_three_halves
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hnP : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hnR
  have hExp := Real.rpow_le_rpow_of_exponent_le hnR (show (-2:ℝ) ≤ -3/2 by norm_num)
  rw [show (-2:ℝ) = -(2:ℕ) by norm_num,Real.rpow_neg hnP.le,Real.rpow_natCast] at hExp
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hExp hc.le).trans hn

/-- The cutoff grows sufficiently slowly for the original red path
comparison and sufficiently quickly for the original exponential tail. -/
def originalContourBranchCutoff (N : ℕ) : ℕ := ⌈(N:ℝ)^(1/8:ℝ)⌉₊

private theorem originalContourBranchCutoff_atTop :
    Tendsto originalContourBranchCutoff atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      tendsto_natCast_atTop_atTop)

private theorem originalContourBranchCutoff_leading (N : ℕ) :
    (N:ℝ) ≤ (originalContourBranchCutoff N:ℝ)^8 := by
  have hx : (N:ℝ)^(1/8:ℝ) ≤ originalContourBranchCutoff N := Nat.le_ceil _
  have hc := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) hx 8
  rw [←Real.rpow_natCast ((N:ℝ)^(1/8:ℝ)) 8,←Real.rpow_mul (Nat.cast_nonneg N),
    show (1/8:ℝ)*(8:ℕ) = 1 by norm_num,Real.rpow_one] at hc
  exact hc

/-- The size-conditioned original finite angle tree has no one-sided
run as long as the chosen subpower cutoff with probability tending
to one. The result uses the actual coefficient of that same cell law. -/
theorem original_fixedSize_max_extreme_branch_vanishes :
    Tendsto (fun N : ℕ => (fixedSizeTreeMeasure 0 N).real
      {t : FiniteTree | originalContourBranchCutoff N ≤ maxExtremeBranchLength (decode t.1 t.2)})
      atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hTail⟩ := fixedSizeTreeMeasure_max_extreme_tail
  obtain ⟨c,hc,hAtom⟩ := original_critical_size_atom_lower
  have hρR : ‖ρ.toReal‖ < 1 := by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using (ENNReal.toReal_lt_toReal (hρ.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hρ
  have hGeom := ((summable_pow_mul_geometric_of_norm_lt_one 24 hρR).tendsto_atTop_zero).comp
    originalContourBranchCutoff_atTop
  have hUpper : Tendsto (fun N : ℕ => (4/c)*((originalContourBranchCutoff N:ℝ)^24 *
      ρ.toReal^(originalContourBranchCutoff N))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (tendsto_const_nhds (x := 4/c)).mul hGeom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) ?_
  filter_upwards [hAtom,eventually_ge_atTop (1:ℕ),
    (tendsto_atTop.1 originalContourBranchCutoff_atTop) 1] with N hmass hN hK
  let m := (criticalTreeMeasure 0).real {t : FiniteTree | t.1.numLeaves = N}
  let k := originalContourBranchCutoff N
  let B : Set FiniteTree := {t | k ≤ maxExtremeBranchLength (decode t.1 t.2)}
  let μ := fixedSizeTreeMeasure 0 N
  have hθ : (0:ℝ) ∈ Ico 0 Real.pi := ⟨le_rfl,Real.pi_pos⟩
  have hNpos : 0 < N := by omega
  have hNreal : (0:ℝ) < N := Nat.cast_pos.mpr hNpos
  have hm : 0 < m := (div_pos hc (by positivity : (0:ℝ) < (N:ℝ)^2)).trans_le hmass
  have hmp := CriticalNormalization.actual_critical_size_probability_positive_finite 0 hθ N hNpos
  have hRfinite :
      (criticalTreeMeasure 0 {t : FiniteTree | t.1.numLeaves = N})⁻¹ *
        ((2 * (2 * N - 1) : ℕ) : ℝ≥0∞) * ρ^k ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hmp.1.ne') (ENNReal.natCast_ne_top _))
      (ENNReal.pow_ne_top (hρ.trans ENNReal.one_lt_top).ne)
  have hBound := ENNReal.toReal_mono hRfinite (hTail 0 hθ N k hNpos (by exact hK))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_pow] at hBound
  have hInv : m⁻¹ ≤ (N:ℝ)^2/c := by
    have hv := (inv_le_inv₀ hm (div_pos hc (by positivity : (0:ℝ) < (N:ℝ)^2))).mpr hmass
    simpa only [inv_div] using hv
  have hCard : ((2 * (2 * N - 1) : ℕ) : ℝ) ≤ 4*(N:ℝ) := by
    exact_mod_cast (by omega : 2 * (2 * N - 1) ≤ 4 * N)
  have hPoly : (N:ℝ)^3 ≤ (k:ℝ)^24 := by
    have he := pow_le_pow_left₀ (Nat.cast_nonneg N) (originalContourBranchCutoff_leading N) 3
    simpa only [←pow_mul] using he
  calc
    μ.real B ≤ m⁻¹ * ((2 * (2 * N - 1) : ℕ) : ℝ) * ρ.toReal^k := hBound
    _ ≤ ((N:ℝ)^2/c) * (4*(N:ℝ)) * ρ.toReal^k := by gcongr
    _ = (4/c)*((N:ℝ)^3*ρ.toReal^k) := by ring
    _ ≤ _ := by gcongr

end WP.V5.Brownian.BC
