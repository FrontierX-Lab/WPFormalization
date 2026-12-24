import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.CriticalPlanarDensity
import Mathlib.Analysis.Normed.Group.Tannery

/-! The actual FULL planar density divided by n converges to the literal
critical cap/Bessel density in the all-genus dense regime. The ALL-k
exchange is justified by the proved common summable majorant. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

theorem all_genus_full_planar_density_moving_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hgp : ∀ j, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Ls : ℕ → ℝ) (hLs : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => planarCutDensity P (gs j) (ns j) (Ls j) / (ns j : ℝ) -
      criticalPlanarDensity P G (Ls j)) atTop (𝓝 0) := by
  let W (j k : ℕ) := if 2 ≤ k ∧ k ≤ ns j then
    planarAllocationDensity P (gs j) (ns j) k (Ls j) / (ns j : ℝ) else 0
  let C (j k : ℕ) := if 2 ≤ k then criticalPlanarAllocationDensity P k (Ls j) else 0
  obtain ⟨D, hD, N, _, hb⟩ := all_positive_genus_allocation_majorant P G L₀ hL₀
  have hC := critical_allocation_majorant_from_actual P G L₀ hL₀ D N hb
  have hpoint (k : ℕ) : Tendsto (fun j => W j k - C j k) atTop (𝓝 0) := by
    by_cases hk : 2 ≤ k
    · apply (all_genus_allocation_moving_limit P G gs ns hgp hn hd k hk L₀ hL₀ Ls hLs).congr'
      filter_upwards [hn.eventually_ge_atTop k] with j hj
      simp only [W, C, hk, hj, and_self, ite_true]
    · simp only [W, C, hk, false_and, ite_false, sub_self]
      exact tendsto_const_nhds
  have hWbound (j : ℕ) (hj : N ≤ ns j) (k : ℕ) :
      0 ≤ W j k ∧ W j k ≤ D * singleCapMajorant P 0 k := by
    by_cases hk : 2 ≤ k ∧ k ≤ ns j
    · simpa only [W, ite_eq_left hk] using hb (gs j) (hgp j) (ns j) hj k hk.1 hk.2 (Ls j) (hLs j)
    · simp only [W, ite_eq_right hk]
      exact ⟨le_rfl, mul_nonneg hD.le (critical_cap_majorant_nonneg P k)⟩
  have hMs := single_cap_majorant_summable P 0
  have ht := tendsto_tsum_of_dominated_convergence (hMs.mul_left (2 * D)) hpoint (by
    filter_upwards [hn.eventually_ge_atTop N] with j hj
    intro k
    have hw := hWbound j hj k
    have hc : 0 ≤ C j k ∧ C j k ≤ D * singleCapMajorant P 0 k := hC k (Ls j) (hLs j)
    calc
      ‖W j k - C j k‖ ≤ ‖W j k‖ + ‖C j k‖ := norm_sub_le _ _
      _ = W j k + C j k := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw.1, abs_of_nonneg hc.1]
      _ ≤ D * singleCapMajorant P 0 k + D * singleCapMajorant P 0 k := add_le_add hw.2 hc.2
      _ = (2 * D) * singleCapMajorant P 0 k := by ring)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop N] with j hj
  have hWs : Summable (W j) := Summable.of_norm_bounded (hMs.mul_left D) (fun k => by
    have h := hWbound j hj k
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  have hCs : Summable (C j) := (critical_allocation_hasSum P G (Ls j) (hLs j).1).summable
  rw [hWs.tsum_sub hCs]
  have hWsum : (∑' k, W j k) = planarCutDensity P (gs j) (ns j) (Ls j) / (ns j : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range (ns j + 1)) (fun k hk => by
      have hnlt : ns j < k := by
        have h : ns j + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
        omega
      simp only [W, show ¬k ≤ ns j by omega, and_false, ite_false])]
    rw [planarCutDensity_eq_allocation_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ ns j := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    by_cases hk2 : 2 ≤ k <;>
      simp only [W, hk2, hkn, and_self, false_and, ite_true, ite_false, zero_div]
  rw [hWsum]
  exact congrArg (fun t : ℝ => planarCutDensity P (gs j) (ns j) (Ls j) / (ns j : ℝ) - t)
    (critical_allocation_hasSum P G (Ls j) (hLs j).1).tsum_eq

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
