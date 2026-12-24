import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedActualCuspRemoval
import Papers.WP.Proof.External.Classical.FixedGenusBoundedBoundary
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.PhysicalKernel

/-! Actual fixed-allocation root factors at every fixed genus. The only
bounded-boundary input is the already approved fixed-g,p physical-box
volume theorem. It supplies no uniformity in genus or cap degree. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

lemma shifted_cusp_fraction_tendsto_one (k : ℕ) :
    Tendsto (fun n : ℕ => (n - k : ℕ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  have h' : Tendsto (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.cast_sub (by omega : k ≤ n)]
  field_simp

lemma fixed_actual_planar_root_prefactor (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) * cuspVolume G g (n - k + 1) /
      ((n : ℝ) * cuspVolume G g n)) atTop
        (𝓝 ((xCritical / (2 * Real.pi ^ 2)) ^ (k - 1))) := by
  have h := (fixed_actual_k_cusp_removal P G g (k - 1)).mul
    (shifted_cusp_fraction_tendsto_one (k - 1))
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (k + 3)] with n hn
  have hprev : k - 1 + 1 = k := by omega
  have hsub : n - (k - 1) = n - k + 1 := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hv := actual_volume_nonzero_of_three_cusps P G g n (by omega)
  rw [← hprev, Nat.descFactorial_succ, Nat.cast_mul, hprev, hsub]
  field_simp

lemma fixed_actual_boundary_relative_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    TendstoUniformlyOn (fun n L => oneBoundaryEnd P g (n - k) L /
      cuspVolume G g (n - k + 1)) (boundaryFactor y₀) atTop (Icc (0 : ℝ) L₀) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  obtain ⟨N, hN, hbox⟩ := Geometry.Classical.fixed_genus_bounded_boundary P G g 1 L₀ hL₀
    (eps / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (N + k)] with n hn
  intro L hL
  have hs : Stable g (n - k + 1) := by unfold Stable; omega
  have hb := hbox (n - k) (by omega) (fun _ => L) (fun _ => hL)
  rw [Nat.add_comm 1 (n - k), Fin.prod_univ_one,
    ← oneBoundaryEnd_eq_wpVolume P G g (n - k) hs L hL.1] at hb
  simpa only [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt hb
    (show eps / 2 < eps by linarith)

lemma fixed_actual_boundary_moving_difference (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (Ls : ℕ → ℝ) (hLs : ∀ n, Ls n ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun n => oneBoundaryEnd P g (n - k) (Ls n) /
      cuspVolume G g (n - k + 1) - boundaryFactor y₀ (Ls n)) atTop (𝓝 (0 : ℝ)) := by
  have hu := fixed_actual_boundary_relative_uniform P G g k L₀ hL₀
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu eps heps] with n hn
  simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hn (Ls n) (hLs n)

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
