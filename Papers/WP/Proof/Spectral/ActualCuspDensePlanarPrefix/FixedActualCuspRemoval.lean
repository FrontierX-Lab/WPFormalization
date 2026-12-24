import Papers.WP.Proof.Volumes.FixedGenusAdjacentCuspRatio
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

/-! Every FIXED number of cusp removals in actual geometric WP volumes.
The genus may be any fixed nonnegative integer. No uniformity in genus or
in the removal index is asserted or inserted as an assumption. -/
noncomputable section
set_option autoImplicit false
universe u v
open Filter
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.Task2.CoefficientsWindows

lemma actual_volume_nonzero_of_three_cusps (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n : ℕ) (hn : 3 ≤ n) :
    cuspVolume G g n ≠ 0 :=
  (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n
    (by unfold Stable; omega) (by omega)).ne'

theorem fixed_actual_one_cusp_removal (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * cuspVolume G g (n - 1) / cuspVolume G g n)
      atTop (𝓝 (xCritical / (2 * Real.pi ^ 2))) := by
  have h := (WP.V5.Stage1.HTStatementAudit.fixed_genus_adjacent_cusp_ratio P G g).comp
    (tendsto_sub_atTop_nat 1)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [show n - 1 + 1 = n by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  congr 2
  ring

theorem fixed_actual_k_cusp_removal (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) * cuspVolume G g (n - k) /
      cuspVolume G g n) atTop (𝓝 ((xCritical / (2 * Real.pi ^ 2)) ^ k)) := by
  induction k with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    simp only [Nat.descFactorial_zero, Nat.cast_one, Nat.sub_zero, one_mul, pow_zero,
      div_self (actual_volume_nonzero_of_three_cusps P G g n hn)]
  | succ k ih =>
    have h := ih.mul ((fixed_actual_one_cusp_removal P G g).comp (tendsto_sub_atTop_nat k))
    rw [← pow_succ] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (k + 4)] with n hn
    have hv := actual_volume_nonzero_of_three_cusps P G g (n - k) (by omega)
    have hvn := actual_volume_nonzero_of_three_cusps P G g n (by omega)
    dsimp only [Function.comp_apply]
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    field_simp

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
