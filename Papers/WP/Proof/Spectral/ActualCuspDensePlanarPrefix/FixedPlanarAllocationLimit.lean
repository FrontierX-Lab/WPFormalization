import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedActualBoundaryPrefix

/-! Each fixed cap allocation in the ORIGINAL ALL-k physical density.
The source density is not replaced by an asymptotic model: its exact
actual-volume factorization is proved, with moving physical lengths. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

def planarAllocationDensity (P : PsiTheory) (g n k : ℕ) (L : ℝ) : ℝ :=
  (n.descFactorial k : ℝ) / (volumeModel P g n * (k.factorial : ℝ)) *
    oneBoundaryEnd P g (n - k) L * oneBoundaryEnd P 0 k L

def criticalPlanarAllocationDensity (P : PsiTheory) (k : ℕ) (L : ℝ) : ℝ :=
  (xCritical / (2 * Real.pi ^ 2)) ^ (k - 1) * boundaryFactor y₀ L *
    (oneBoundaryEnd P 0 k L / (k.factorial : ℝ))

lemma planarCutDensity_eq_allocation_sum (P : PsiTheory) (g n : ℕ) (L : ℝ) :
    planarCutDensity P g n L = ∑ k ∈ Finset.range (n + 1),
      if 2 ≤ k then planarAllocationDensity P g n k L else 0 := rfl

lemma fixed_allocation_volume_factorization (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ) (hn : k + 3 ≤ n) (L : ℝ) :
    planarAllocationDensity P g n k L / (n : ℝ) =
      ((n.descFactorial k : ℝ) * cuspVolume G g (n - k + 1) /
        ((n : ℝ) * cuspVolume G g n)) *
      (oneBoundaryEnd P 0 k L / (k.factorial : ℝ)) *
      (oneBoundaryEnd P g (n - k) L / cuspVolume G g (n - k + 1)) := by
  have hs : Stable g n := by unfold Stable; omega
  have hparent := Geometry.cuspVolume_eq_volumeModel P G g n hs
  have hvr := actual_volume_nonzero_of_three_cusps P G g (n - k + 1) (by omega)
  have hvp := actual_volume_nonzero_of_three_cusps P G g n (by omega)
  have hnf : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold planarAllocationDensity
  rw [← hparent]
  field_simp

theorem fixed_allocation_moving_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) (hk : 2 ≤ k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (cs : ℕ → ℕ) (hcs : Tendsto cs atTop atTop)
    (Ls : ℕ → ℝ) (hLs : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => planarAllocationDensity P g (cs j) k (Ls j) / (cs j : ℝ) -
      criticalPlanarAllocationDensity P k (Ls j)) atTop (𝓝 (0 : ℝ)) := by
  let a := (xCritical / (2 * Real.pi ^ 2)) ^ (k - 1)
  let A (j : ℕ) := ((cs j).descFactorial k : ℝ) * cuspVolume G g (cs j - k + 1) /
    ((cs j : ℝ) * cuspVolume G g (cs j))
  let d (L : ℝ) := oneBoundaryEnd P 0 k L / (k.factorial : ℝ)
  let b (L : ℝ) := boundaryFactor y₀ L
  have hA : Tendsto A atTop (𝓝 a) :=
    (fixed_actual_planar_root_prefactor P G g k (by omega)).comp hcs
  have hAb : ∀ᶠ j in atTop, |A j| ≤ |a| + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hA 1 (by norm_num)] with j hj
    have htri := abs_add_le (A j - a) a
    simp only [sub_add_cancel] at htri
    have hh : |A j - a| < 1 := by simpa only [Real.dist_eq] using hj
    linarith
  have hdcont : Continuous d := by unfold d oneBoundaryEnd boundaryVolumeModel; fun_prop
  have hbcont : Continuous b := by
    simpa only [b, Function.comp_def, id] using boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (⟨y₀, ⟨y₀_pos.le, le_rfl⟩⟩ :
        Icc (0 : ℝ) y₀))).prodMk continuous_id)
  obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hdcont.continuousOn
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbcont.continuousOn
  let D := max 1 Md
  let B := max 1 Mb
  have hDb (j : ℕ) : |d (Ls j)| ≤ D :=
    (hMd (Ls j) (hLs j)).trans (le_max_right _ _)
  have hBb (j : ℕ) : |b (Ls j)| ≤ B :=
    (hMb (Ls j) (hLs j)).trans (le_max_right _ _)
  have hbound : Tendsto (fun j => oneBoundaryEnd P g (cs j - k) (Ls j) /
      cuspVolume G g (cs j - k + 1) - b (Ls j)) atTop (𝓝 (0 : ℝ)) := by
    have hu := fixed_actual_boundary_relative_uniform P G g k L₀ hL₀
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [hcs.eventually (Metric.tendstoUniformlyOn_iff.mp hu eps heps)] with j hj
    simpa only [Real.dist_eq, sub_zero, b, abs_sub_comm] using hj (Ls j) (hLs j)
  have h1 := bdd_le_mul_tendsto_zero' ((|a| + 1) * D)
    (by
      filter_upwards [hAb] with j hj
      rw [abs_mul]
      exact mul_le_mul hj (hDb j) (abs_nonneg _) (by positivity)) hbound
  have h2 := bdd_le_mul_tendsto_zero' (B * D)
    (Eventually.of_forall (fun j => by
      rw [abs_mul]
      exact mul_le_mul (hBb j) (hDb j) (abs_nonneg _) (by dsimp [B]; positivity)))
    (by simpa only [sub_self] using hA.sub_const a)
  have h := h1.add h2
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [hcs.eventually_ge_atTop (k + 3)] with j hj
  rw [fixed_allocation_volume_factorization P G g (cs j) k hj (Ls j)]
  dsimp only [A, b, d, a, criticalPlanarAllocationDensity]
  ring

theorem fixed_allocation_density_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) (hk : 2 ≤ k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    TendstoUniformlyOn (fun n L => planarAllocationDensity P g n k L / (n : ℝ))
      (criticalPlanarAllocationDensity P k) atTop (Icc (0 : ℝ) L₀) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  by_contra h
  have hbad : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ L : ℝ, L ∈ Icc (0 : ℝ) L₀ ∧
      ¬dist (criticalPlanarAllocationDensity P k L)
        (planarAllocationDensity P g n k L / (n : ℝ)) < eps := by
    simpa only [Filter.eventually_atTop, not_exists, not_forall, not_and,
      exists_prop] using h
  choose cs hcs Ls hLs herr using hbad
  have hcstop : Tendsto cs atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hcs j)
  have hm := fixed_allocation_moving_limit P G g k hk L₀ hL₀ cs hcstop Ls hLs
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hm eps heps).exists
  exact herr j (by simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hj)

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
