import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalHeightConcentration
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalSizeConditioning
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The uniform original physical length error vanishes at its genuine
fixed-size half-type law on all depths within the diffusive range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry CoefficientRoot

private theorem originalHalfType_size_atom_lower_three_halves :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ)^(-3 / 2 : ℝ) ≤
        (criticalTreeMeasure (Real.pi / 2)).real {t : FiniteTree | t.1.numLeaves = N} := by
  let θ := Real.pi / 2
  have hθ : θ ∈ Ico 0 Real.pi := halfType.property
  let d := H θ * coefficientConstant
  have hd : 0 < d := by
    have hH : 0 < H θ := by rw [← criticalH_eq_native]; exact WP.V5.BC.criticalH_pos θ hθ
    have hC : 0 < coefficientConstant := by
      unfold coefficientConstant
      exact div_pos WP.firstJ0Zero_pos (by positivity)
    exact mul_pos hH hC
  have hF := criticalF_native_pos θ ⟨hθ.1,hθ.2.le⟩
  refine ⟨d / (2 * Fcrit θ),by positivity,?_⟩
  have hHalf : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) < xiCrit^n * (treeCoefficient n θ).toReal / (d * (n : ℝ)^(-3 / 2 : ℝ)) :=
    (tendsto_order.1 (actual_tree_coefficient_limit θ hθ)).1 _ (by norm_num)
  filter_upwards [hHalf,eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  have hnP : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hA := (lt_div_iff₀ (mul_pos hd (Real.rpow_pos_of_pos hnP _))).mp hn
  rw [criticalTreeMeasure_real_nonrootSize]
  apply (le_div_iff₀ hF).mpr
  calc
    _ = (1 / 2 : ℝ) * (d * (n : ℝ)^(-3 / 2 : ℝ)) := by field_simp
    _ ≤ _ := hA.le

private theorem originalHalfType_size_atom_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c / (N : ℝ)^2 ≤
        (criticalTreeMeasure (Real.pi / 2)).real {t : FiniteTree | t.1.numLeaves = N} := by
  obtain ⟨c,hc,h⟩ := originalHalfType_size_atom_lower_three_halves
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hExp := Real.rpow_le_rpow_of_exponent_le h₁ (show (-2 : ℝ) ≤ -3 / 2 by norm_num)
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num,
    Real.rpow_neg ((zero_le_one : (0 : ℝ) ≤ 1).trans h₁),Real.rpow_natCast] at hExp
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hExp hc.le).trans hn

/-- Under the true fixed physical size law, uniformly up to any fixed
multiple of the square-root size, the original binary ancestor lengths
agree after rescaling with the mean edge length times the true ordinary depth. -/
theorem originalHalfType_fixedSize_physicalHeightErrorBelow_vanishes
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) (κ : ℕ → ℕ)
    (hκ : ∀ᶠ N : ℕ in atTop, (κ N : ℝ) ≤ K * Real.sqrt (N : ℝ)) :
    Tendsto (fun N : ℕ => (fixedSizeTreeMeasure (Real.pi / 2) N).real
      (actualOrdinaryPhysicalHeightErrorBelow (κ N) (ε * Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
  let θ := Real.pi / 2
  have hθ : θ ∈ Ico 0 Real.pi := halfType.property
  let μ := criticalTreeMeasure θ
  obtain ⟨b,hb,hBound⟩ := actualOrdinaryPhysicalHeightErrorBelow_measure_le K ε hK hε
  obtain ⟨c,hc,hAtom⟩ := originalHalfType_size_atom_lower
  have hSqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun N : ℕ => (2 * (K + 1) / c) *
      ((Real.sqrt (N : ℝ))^5 * Real.exp (-(b * Real.sqrt (N : ℝ))))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 b hb).comp hSqrt
    simpa only [Function.comp_def,show (5 : ℝ) = (5 : ℕ) by norm_num,Real.rpow_natCast,
      neg_mul,mul_zero] using
      (tendsto_const_nhds (x := 2 * (K + 1) / c)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hAtom,hκ,eventually_gt_atTop (0 : ℕ),hSqrt.eventually_ge_atTop 1]
    with N hN hK' hN₀ hR
  let A : Set FiniteTree := {t | t.1.numLeaves = N}
  let r := Real.sqrt (N : ℝ)
  let E := actualOrdinaryPhysicalHeightErrorBelow (κ N) (ε * r)
  let M := (((κ N + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-(b * r)))))
  have hμ : fixedSizeTreeMeasure θ N E ≤ (μ A)⁻¹ * M := by
    rw [← CriticalNormalization.actual_fixedSize_is_critical_conditioning θ hθ N hN₀,
      ProbabilityTheory.cond_apply (measurableSet_nonrootSize N)]
    exact mul_le_mul_of_nonneg_left ((measure_mono inter_subset_right).trans
      (hBound r (κ N) (Real.sqrt_nonneg _) hK')) bot_le
  have hPos := CriticalNormalization.actual_critical_size_probability_positive_finite θ hθ N hN₀
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have hTransfer := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hPos.1.ne') hM) hμ
  have hDen : 0 < c / (N : ℝ)^2 := by positivity
  have hInv : (μ.real A)⁻¹ ≤ (N : ℝ)^2 / c := by
    simpa only [inv_div] using (inv_le_inv₀ (hDen.trans_le hN) hDen).mpr hN
  have hCount : ((κ N + 1 : ℕ) : ℝ) ≤ (K + 1) * r := by
    push_cast
    nlinarith
  have hSquare : r^2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  calc
    _ ≤ ((μ A)⁻¹ * M).toReal := hTransfer
    _ = (μ.real A)⁻¹ * (((κ N + 1 : ℕ) : ℝ) * (2 * Real.exp (-(b * r)))) := by
      change _ = (μ A).toReal⁻¹ * _
      simp only [M,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
        ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    _ ≤ ((N : ℝ)^2 / c) * (((K + 1) * r) * (2 * Real.exp (-(b * r)))) := by gcongr
    _ = _ := by
      change _ = (2 * (K + 1) / c) * (r^5 * Real.exp (-(b * r)))
      rw [← hSquare]
      ring

end WP.V5.Brownian.BC.OrdinaryOffspring
