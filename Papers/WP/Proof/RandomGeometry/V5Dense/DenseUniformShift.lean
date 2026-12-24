import Papers.WP.Proof.RandomGeometry.V5Dense.DenseSequentialShift

/-! The paper's genuine uniform growing-shift statement, proved from the
actual critical variance factor and the existing sequential local limit.
The only inherited nonstandard root is the already registered GIKM theorem. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseShifts
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry
open scoped Topology

/-- Actual standardized shifts on the whole C/epsilon window. -/
theorem standardized_shift_le (g n u : ℕ) (C : ℝ)
    (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hε : 0 < denseEpsilon g n)
    (hv : 1 ≤ denseEpsilon g n ^ 2 * euler Psi (primitiveSaddleX g n))
    (hu : (u : ℝ) ≤ C / denseEpsilon g n) :
    0 ≤ (u : ℝ) / standardDeviation g n ∧
      (u : ℝ) / standardDeviation g n ≤ C / Real.sqrt (complexity g 1 : ℝ) := by
  have hσ := standardDeviation_pos g n hg hn
  have hh : 0 < (complexity g 1 : ℝ) := by
    rw [primitive_complexity g hg]
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hx := general_planar_saddle_mem g n hg hn
  have hvar : 0 < euler Psi (primitiveSaddleX g n) :=
    mul_pos hx.1 (Analysis.Psi_deriv_pos_interior _ ⟨hx.1.le,hx.2⟩)
  have hσsq : standardDeviation g n ^ 2 =
      (complexity g 1 : ℝ) * euler Psi (primitiveSaddleX g n) :=
    Real.sq_sqrt (mul_pos hh hvar).le
  have hmul : (complexity g 1 : ℝ) ≤
      denseEpsilon g n ^ 2 * ((complexity g 1 : ℝ) * euler Psi (primitiveSaddleX g n)) := by
    nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hv)]
  have hroot : Real.sqrt (complexity g 1 : ℝ) ≤ denseEpsilon g n * standardDeviation g n := by
    have he := Real.sq_sqrt hh.le
    have he2 : (denseEpsilon g n * standardDeviation g n)^2 =
        denseEpsilon g n^2*((complexity g 1 : ℝ)*euler Psi (primitiveSaddleX g n)) := by
      rw [mul_pow,hσsq]
    nlinarith [Real.sqrt_nonneg (complexity g 1 : ℝ),mul_pos hε hσ]
  refine ⟨div_nonneg (Nat.cast_nonneg _) hσ.le,?_⟩
  apply (div_le_div_iff₀ hσ (Real.sqrt_pos.mpr hh)).mpr
  calc
    (u : ℝ)*Real.sqrt (complexity g 1 : ℝ) ≤
        (u : ℝ)*(denseEpsilon g n*standardDeviation g n) :=
      mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg _)
    _ = ((u : ℝ)*denseEpsilon g n)*standardDeviation g n := by ring
    _ ≤ C*standardDeviation g n :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hε).mp hu) hσ.le

/-- The growing window really lies in the nonnegative coefficient range;
this is deduced, not imposed in the final shift statement. -/
theorem dense_window_data (n : ℕ → ℕ) (hn : DenseGrowth n) (C : ℝ) :
    ∀ᶠ g in atTop, 1 ≤ g ∧ 2 ≤ n g ∧ 0 < denseEpsilon g (n g) ∧
      1 ≤ denseEpsilon g (n g)^2*euler Psi (primitiveSaddleX g (n g)) ∧
      (∀ u : ℕ, (u : ℝ) ≤ C/denseEpsilon g (n g) → u ≤ n g-1) := by
  have hvariance := (dense_variance_factor_tendsto n hn).eventually_const_lt (by norm_num : (1 : ℝ) < 5/4)
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2,
      hvariance,(epsilon_model_center_tendsto n hn).eventually_ge_atTop C] with g hg hng hv hm
  have hx := general_planar_saddle_mem g (n g) hg hng
  have hε : 0 < denseEpsilon g (n g) := by
    unfold denseEpsilon
    exact sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  refine ⟨hg,hng,hε,hv.le,?_⟩
  intro u hu
  have huR : (u : ℝ) ≤ ((n g-1 : ℕ) : ℝ) := by
    apply (mul_le_mul_iff_right₀ hε).mp
    have hw := (le_div_iff₀ hε).mp hu
    nlinarith
  exact_mod_cast huR

/-- Whole eq:dense-shifts: the ACTUAL normalized coefficient ratio tends
uniformly to one for every fixed window 0<=u<=C/epsilon. DenseGrowth is
n/g→∞; no subcubic hypothesis and no shift<=m premise are inserted. -/
theorem dense_shifts_uniform (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (C : ℝ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ g in atTop, ∀ u : ℕ, (u : ℝ) ≤ C/denseEpsilon g (n g) →
      |shiftedRatio P g (n g) u-1| ≤ η := by
  classical
  by_contra hnot
  have hbad : ∃ᶠ g in atTop, ∃ u : ℕ,
      (u : ℝ) ≤ C/denseEpsilon g (n g) ∧ η < |shiftedRatio P g (n g) u-1| := by
    simpa only [not_forall,not_imp,not_le,exists_prop] using (not_eventually.mp hnot)
  obtain ⟨gs,hmono,hgs⟩ := extraction_of_frequently_atTop
    (hbad.and_eventually (dense_window_data n hn C))
  choose us hwindow hbadus using fun j => (hgs j).1
  have hg : Tendsto gs atTop atTop := hmono.tendsto_atTop
  have hgp : ∀ j, 1 ≤ gs j := fun j => (hgs j).2.1
  have hnp : ∀ j, 2 ≤ n (gs j) := fun j => (hgs j).2.2.1
  have hu : ∀ j, us j ≤ n (gs j)-1 := fun j => (hgs j).2.2.2.2.2 (us j) (hwindow j)
  have hbound : ∀ j, 0 ≤ (us j : ℝ)/standardDeviation (gs j) (n (gs j)) ∧
      (us j : ℝ)/standardDeviation (gs j) (n (gs j)) ≤ C/Real.sqrt (complexity (gs j) 1 : ℝ) :=
    fun j => standardized_shift_le _ _ _ C (hgp j) (hnp j)
      (hgs j).2.2.2.1 (hgs j).2.2.2.2.1 (hwindow j)
  have hupper : Tendsto (fun j => C/Real.sqrt (complexity (gs j) 1 : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp ((Analysis.complexity_real_tendsto_atTop 1).comp hg)).const_div_atTop C
  have hstd := squeeze_zero (fun j => (hbound j).1) (fun j => (hbound j).2) hupper
  have hratio := shiftedRatio_tendsto_one P gs (fun j => n (gs j)) us hg
    ((dense_cusps_tendsto n hn).comp hg) hgp hnp hu hstd
  have hclose := Metric.tendsto_nhds.mp hratio η hη
  have hfalse : ∀ᶠ j : ℕ in atTop, False := by
    filter_upwards [hclose] with j hj
    have hj' : |shiftedRatio P (gs j) (n (gs j)) (us j)-1| < η := by
      simpa only [Real.dist_eq] using hj
    exact (not_lt_of_ge hj'.le) (hbadus j)
  exact (Filter.Eventually.exists hfalse).choose_spec

#print axioms standardized_shift_le
#print axioms dense_window_data
#print axioms dense_shifts_uniform
end WP.V5.DenseShifts
