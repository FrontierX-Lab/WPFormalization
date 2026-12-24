import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.PositiveGenusAllocationMajorant
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.AllGenusPlanarWPMean

/-! Complete ALL-k critical-density convergence at fixed positive genus,
including genus one. The limit is the original actual cap/Bessel density. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

theorem fixed_positive_genus_full_density_moving_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g)
    (ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Ls : ℕ → ℝ) (hLs : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => planarCutDensity P g (ns j) (Ls j) / (ns j : ℝ) -
      criticalPlanarDensity P G (Ls j)) atTop (𝓝 0) := by
  let W (j k : ℕ) := if 2 ≤ k ∧ k ≤ ns j then
    planarAllocationDensity P g (ns j) k (Ls j) / (ns j : ℝ) else 0
  let C (j k : ℕ) := if 2 ≤ k then criticalPlanarAllocationDensity P k (Ls j) else 0
  obtain ⟨D, hD, N, _, hb⟩ := positive_genus_all_allocation_majorant P G g hg L₀ hL₀
  have hC (k : ℕ) (L : ℝ) (hL : L ∈ Icc (0 : ℝ) L₀) :
      0 ≤ (if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0) ∧
      (if 2 ≤ k then criticalPlanarAllocationDensity P k L else 0) ≤
        D * singleCapMajorant P 0 k := by
    by_cases hk : 2 ≤ k
    · simp only [ite_eq_left hk]
      have ht := fixed_allocation_moving_limit P G g k hk L₀ hL₀ id tendsto_id
        (fun _ => L) (fun _ => hL)
      have hlim : Tendsto (fun n : ℕ => planarAllocationDensity P g n k L / (n : ℝ))
          atTop (𝓝 (criticalPlanarAllocationDensity P k L)) := by
        simpa only [sub_add_cancel, zero_add, id_eq] using
          ht.add_const (criticalPlanarAllocationDensity P k L)
      have he : ∀ᶠ n in atTop, 0 ≤ planarAllocationDensity P g n k L / (n : ℝ) ∧
          planarAllocationDensity P g n k L / (n : ℝ) ≤ D * singleCapMajorant P 0 k := by
        filter_upwards [eventually_ge_atTop (max N k)] with n hn'
        exact hb n (by omega) k hk (by omega) L hL
      exact ⟨ge_of_tendsto hlim (he.mono fun _ h => h.1),
        le_of_tendsto hlim (he.mono fun _ h => h.2)⟩
    · simp only [singleCapMajorant, ite_eq_right hk, mul_zero, le_refl, and_self]
  have hpoint (k : ℕ) : Tendsto (fun j => W j k - C j k) atTop (𝓝 0) := by
    by_cases hk : 2 ≤ k
    · apply (fixed_allocation_moving_limit P G g k hk L₀ hL₀ ns hn Ls hLs).congr'
      filter_upwards [hn.eventually_ge_atTop k] with j hj
      simp only [W, C, hk, hj, and_self, ite_true]
    · simp only [W, C, hk, false_and, ite_false, sub_self]
      exact tendsto_const_nhds
  have hWbound (j : ℕ) (hj : N ≤ ns j) (k : ℕ) :
      0 ≤ W j k ∧ W j k ≤ D * singleCapMajorant P 0 k := by
    by_cases hk : 2 ≤ k ∧ k ≤ ns j
    · simpa only [W, ite_eq_left hk] using hb (ns j) hj k hk.1 hk.2 (Ls j) (hLs j)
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
  have hWsum : (∑' k, W j k) = planarCutDensity P g (ns j) (Ls j) / (ns j : ℝ) := by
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
  exact congrArg (fun t : ℝ => planarCutDensity P g (ns j) (Ls j) / (ns j : ℝ) - t)
    (critical_allocation_hasSum P G (Ls j) (hLs j).1).tsum_eq

theorem fixed_positive_genus_full_density_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n L => planarCutDensity P g n L / (n : ℝ))
      (criticalPlanarDensity P G) atTop (Icc (0 : ℝ) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  by_contra h
  have hbad : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ L : ℝ, L ∈ Icc (0 : ℝ) R ∧
      ¬dist (criticalPlanarDensity P G L) (planarCutDensity P g n L / (n : ℝ)) < eps := by
    simpa only [Filter.eventually_atTop, not_exists, not_forall, not_and, exists_prop] using h
  choose ns hns Ls hLs herr using hbad
  have hn : Tendsto ns atTop atTop := tendsto_atTop_mono (fun j => hns j) tendsto_id
  have hm := fixed_positive_genus_full_density_moving_limit P G g hg ns hn R hR Ls hLs
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hm eps heps).exists
  exact herr j (by simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using hj)

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
