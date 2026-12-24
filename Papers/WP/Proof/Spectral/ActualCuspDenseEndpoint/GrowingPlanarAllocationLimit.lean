import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.DenseMovingAllocation

/-! Each fixed original allocation has the correct critical limit even
when the genus diverges. Lengths may move throughout a fixed closed box. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma sequential_child_density_top (gs ns : ℕ → ℕ) (hgp : ∀ j, 1 ≤ gs j)
    (k : ℕ) (hkn : ∀ j, k ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) :
    Tendsto (fun j => ((ns j - k + 1 : ℕ) : ℝ) / (gs j : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_atTop_add_const_right _ (-(k : ℝ)) hd)
  exact Eventually.of_forall (fun j => by
    have hgR : (1 : ℝ) ≤ gs j := by exact_mod_cast hgp j
    have hkdiv : (k : ℝ) / (gs j : ℝ) ≤ k := div_le_self (Nat.cast_nonneg _) hgR
    have he : ((ns j - k + 1 : ℕ) : ℝ) / (gs j : ℝ) =
        (ns j : ℝ) / (gs j : ℝ) - (k : ℝ) / (gs j : ℝ) + 1 / (gs j : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (hkn j), Nat.cast_one]
      ring
    dsimp only
    rw [he]
    linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (by linarith : (0 : ℝ) ≤ gs j)])

theorem growing_allocation_moving_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hgp : ∀ j, 2 ≤ gs j) (k : ℕ) (hk : 2 ≤ k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (cs : ℕ → ℕ) (hcs : Tendsto cs atTop atTop)
    (hnp : ∀ j, k + 3 ≤ cs j)
    (hd : Tendsto (fun j => (cs j : ℝ) / (gs j : ℝ)) atTop atTop)
    (Ls : ℕ → ℝ) (hLs : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => planarAllocationDensity P (gs j) (cs j) k (Ls j) / (cs j : ℝ) -
      criticalPlanarAllocationDensity P k (Ls j)) atTop (𝓝 (0 : ℝ)) := by
  let a := (xCritical / (2 * Real.pi ^ 2)) ^ (k - 1)
  let A (j : ℕ) := ((cs j).descFactorial k : ℝ) * cuspVolume G (gs j) (cs j - k + 1) /
    ((cs j : ℝ) * cuspVolume G (gs j) (cs j))
  let d (L : ℝ) := oneBoundaryEnd P 0 k L / (k.factorial : ℝ)
  let b (L : ℝ) := boundaryFactor y₀ L
  have hA : Tendsto A atTop (𝓝 a) :=
    sequential_planar_root_prefactor P G gs cs hg hcs hgp
      (fun j => by have h := hnp j; omega) hd k (by omega)
      (fun j => by have h := hnp j; omega)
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
  have hbound : Tendsto (fun j => oneBoundaryEnd P (gs j) (cs j - k) (Ls j) /
      cuspVolume G (gs j) (cs j - k + 1) - b (Ls j)) atTop (𝓝 (0 : ℝ)) := by
    have hc := sequential_child_density_top gs cs (fun j => by have h := hgp j; omega)
      k (fun j => by have h := hnp j; omega) hd
    have hu := sequential_boundary_relative_critical P G gs (fun j => cs j - k + 1)
      hg (fun _ => by omega) hc L₀ hL₀ Ls hLs
    apply hu.congr'
    exact Eventually.of_forall (fun j => by
      have hj := hgp j
      dsimp only [b]
      rw [oneBoundaryEnd_eq_wpVolume P G (gs j) (cs j - k)
        (by unfold Stable; omega) (Ls j) (hLs j).1])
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
  rw [fixed_allocation_volume_factorization P G (gs j) (cs j) k hj (Ls j)]
  dsimp only [A, b, d, a, criticalPlanarAllocationDensity]
  ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
