import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.ActualLimits
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.RawMeasure

/-! Genuine arbitrary deterministic depths at the actual remaining native
child size n-M. No monotonicity, positive-depth assumption or rate is used.
The bad finite-size branch costs 1 rather than introducing a size-zero law. -/
noncomputable section
namespace WP.V5.Brownian.BC.RawRootDecorationTV
open Common Common.Followup VertexRoot StarFactor MeasurePrefixTV MeasureTheory Filter
open scoped Topology

lemma nativeEventTV_unit_bounds (θ : SpineType) (N h : ℕ) :
    0 ≤ nativeEventTV θ N h ∧ nativeEventTV θ N h ≤ 1 := by
  by_cases hN : 0 < N
  · let P : ProbabilityMeasure (FullPrefixCarrier h) :=
      ⟨finiteActualPrefixLaw θ.val N h, finitePrefixMeasure_probability θ N h hN⟩
    let Q : ProbabilityMeasure (FullPrefixCarrier h) :=
      ⟨infinitePrefixMeasure θ h, infinitePrefixMeasure_probability θ h⟩
    have hP : (0 : Measure (FullPrefixCarrier h)) ≤ P.toMeasure := by
      apply Measure.le_iff.mpr; intro A hA; simp
    have hQ : (0 : Measure (FullPrefixCarrier h)) ≤ Q.toMeasure := by
      apply Measure.le_iff.mpr; intro A hA; simp
    have hb := RootTV.totalVariation_bounds_common P Q 0 hP hQ
    change 0 ≤ WP.V5.Brownian.Classical.measureTotalVariationDistance
        (finiteActualPrefixLaw θ.val N h) (infinitePrefixMeasure θ h) ∧
      WP.V5.Brownian.Classical.measureTotalVariationDistance
        (finiteActualPrefixLaw θ.val N h) (infinitePrefixMeasure θ h) ≤
          1 - (0 : Measure (FullPrefixCarrier h)).real Set.univ at hb
    rw [nativeEventTV, ite_eq_left hN]
    simpa only [prefixEventTV, measureReal_zero, Pi.zero_apply, sub_zero] using hb
  · simp only [nativeEventTV, ite_eq_right hN, le_refl, zero_le_one, and_self]

lemma shifted_depth_ratio (h : ℕ → ℕ)
    (hh : Tendsto (fun n => (h n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun n => (h (n+M) : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hsub := RootNormalizer.nat_sub_div_ratio M
  have hsqrt := hsub.sqrt
  have hinv := hsqrt.inv₀ (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)
  have hinv' : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) /
      Real.sqrt ((n-M : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    convert hinv using 1
    · funext n
      rw [Real.sqrt_div (Nat.cast_nonneg (n-M))]
      simp only [inv_div]
    · norm_num
  have hj := (hh.mul hinv').comp (tendsto_add_atTop_nat M)
  simp only [zero_mul] at hj
  apply hj.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : Real.sqrt ((n+M : ℕ) : ℝ) ≠ 0 := by
    apply (Real.sqrt_pos.mpr _).ne'
    exact_mod_cast (show 0 < n+M by omega)
  dsimp only [Function.comp_def]
  rw [Nat.add_sub_cancel]
  field_simp [hpos]

/-- Invalid/nonpositive residual sizes cost one. This retains the finite
cemetery convention instead of using the scalar zero of nativeEventTV at N0. -/
def residualPrefixCost (θ : SpineType) (h : ℕ → ℕ) (n M : ℕ) : ℝ :=
  if n ≤ M then 1 else nativeEventTV θ (n-M) (h n)

lemma residualPrefixCost_unit_bounds (θ : SpineType) (h : ℕ → ℕ) (n M : ℕ) :
    0 ≤ residualPrefixCost θ h n M ∧ residualPrefixCost θ h n M ≤ 1 := by
  unfold residualPrefixCost
  split_ifs
  · norm_num
  · exact nativeEventTV_unit_bounds θ (n-M) (h n)

theorem actual_fixed_mass_residual_prefix_cost_tendsto (θ : SpineType) (h : ℕ → ℕ)
    (hh : Tendsto (fun n => (h n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun n => residualPrefixCost θ h n M) atTop (𝓝 0) := by
  have hv := MeasurePrefixTV.actual_growing_prefix_comparison.choose_spec.2.2 θ
    (fun n => h (n+M)) (shifted_depth_ratio h hh M)
  have hlim := hv.comp (tendsto_sub_atTop_nat M)
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (M+1)] with n hn
  rw [residualPrefixCost, ite_eq_right (by omega)]
  change nativeEventTV θ (n-M) (h ((n-M)+M)) = nativeEventTV θ (n-M) (h n)
  rw [Nat.sub_add_cancel (by omega : M ≤ n)]

end WP.V5.Brownian.BC.RawRootDecorationTV
