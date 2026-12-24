import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentTest
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedGain

/-! The cost of avoiding all successful residual forests in a band is
uniform over its width. The root label sets the scale of the test. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem excluded_mass {P : Forest → Prop} {F : Finset Forest}
    (h : ∀ t ∈ F, ¬P t) (n : ℕ) :
    restrictedTotal P n + ∑ t ∈ F, treeWeight t ≤ 2 := by
  classical
  let U := (trees n).filter P
  have hd : Disjoint U F := by
    rw [Finset.disjoint_left]
    exact fun t ht hf => h t hf (Finset.mem_filter.mp ht).2
  have he : restrictedTotal P n = ∑ t ∈ U, treeWeight t := by
    simp [restrictedTotal, markedMass, U, Finset.sum_filter]
  rw [he, ← Finset.sum_union hd, ← treeWeight_sum.tsum_eq]
  exact treeWeight_sum.summable.sum_le_tsum _ (fun t _ => (treeWeight_pos _).le)

def testPower (K : ℕ) : ℝ := min 1 (bonus ((1024 * K + 2) * groupSize K) / 1728)

theorem testPower_bounds (K : ℕ) : 0 < testPower K ∧ testPower K ≤ 1 :=
  ⟨lt_min zero_lt_one (div_pos (bonus_pos _) (by norm_num)), min_le_left _ _⟩

variable {K : ℕ} {x y B : ℤ}

theorem failure_cost (hK : 10 ^ 100 ≤ K) (hy : 4 * (K : ℤ) ≤ y) (n : ℕ) :
    restrictedTotal (failure K y) n ≤ 2 - 12 * testPower K / (y : ℝ) ^ 2 := by
  obtain ⟨F, hf, hh⟩ := success_mass hK hy
  have hu := excluded_mass (P := failure K y) (F := F) (fun t ht h => h (hf t ht)) n
  rw [le_sub_iff_add_le]
  refine (add_le_add_right (le_trans ?_ hh) _).trans hu
  have hg : 12 * testPower K ≤ bonus ((1024 * K + 2) * groupSize K) / 144 := by
    have h : testPower K ≤ bonus ((1024 * K + 2) * groupSize K) / 1728 :=
      min_le_right _ _
    linarith
  exact (div_le_div_of_nonneg_right hg (sq_nonneg (y : ℝ))).trans_eq (by
    rw [mul_pow, ← div_mul_eq_div_div]; norm_num)

theorem failure_stopped (hK : 10 ^ 100 ≤ K) (hB : 2 * (K : ℤ) ≤ B)
    {k : ℕ} (hx : 3 * layer B k ≤ 2 * x) (n : ℕ) :
    stoppedMass (failure K) B k n x ≤ layerRate (testPower K) ^ k * hitMass x := by
  have hb : 0 < B := by omega
  obtain ⟨hp, hp'⟩ := testPower_bounds K
  apply stopped_decay _ hb hp hp' _ n hx
  intro i _ y hy _
  have hl : B ≤ layer B i := by
    have h := layer_mono hb (Nat.zero_le i)
    simpa only [layer, pow_zero, mul_one] using h
  exact failure_cost hK (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
