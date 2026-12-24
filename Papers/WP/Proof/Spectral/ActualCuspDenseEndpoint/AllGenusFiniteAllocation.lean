import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.GrowingPlanarAllocationLimit

/-! Fixed-g and diverging-g limits are patched with their exact quantifiers.
The output is uniform over all g>=2 in the dense regime, not only along
a genus-indexed diagonal. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma large_genus_allocation_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k : ℕ) (hk : 2 ≤ k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ g : ℕ, N ≤ g → 2 ≤ g → ∀ n : ℕ, N ≤ n → k + 3 ≤ n →
      (N : ℝ) ≤ (n : ℝ) / (g : ℝ) → ∀ L ∈ Icc (0 : ℝ) L₀,
        |planarAllocationDensity P g n k L / (n : ℝ) -
          criticalPlanarAllocationDensity P k L| < eps := by
  classical
  by_contra hnot
  have hbad : ∀ N : ℕ, ∃ g : ℕ, N ≤ g ∧ 2 ≤ g ∧ ∃ n : ℕ, N ≤ n ∧ k + 3 ≤ n ∧
      (N : ℝ) ≤ (n : ℝ) / (g : ℝ) ∧ ∃ L : ℝ, L ∈ Icc (0 : ℝ) L₀ ∧
        eps ≤ |planarAllocationDensity P g n k L / (n : ℝ) -
          criticalPlanarAllocationDensity P k L| := by
    simpa only [not_exists, not_forall, not_imp, exists_prop, not_lt] using hnot
  choose gs hgs hgp ns hns hnp hd Ls hLs herr using hbad
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop_mono (fun j => hgs j) tendsto_id
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop_mono (fun j => hns j) tendsto_id
  have hden : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => hd j) tendsto_natCast_atTop_atTop
  have ht := growing_allocation_moving_limit P G gs hg hgp k hk L₀ hL₀ ns hn hnp hden Ls hLs
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp ht eps heps).exists
  exact (not_lt_of_ge (herr j)) (by simpa only [Real.dist_eq, sub_zero] using hj)

theorem all_genus_finite_allocation_dense_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (k : ℕ) (hk : 2 ≤ k)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, N ≤ n →
      (N : ℝ) ≤ (n : ℝ) / (g : ℝ) → ∀ L ∈ Icc (0 : ℝ) L₀,
        |planarAllocationDensity P g n k L / (n : ℝ) -
          criticalPlanarAllocationDensity P k L| < eps := by
  classical
  obtain ⟨B, hB⟩ := large_genus_allocation_uniform P G k hk L₀ hL₀ eps heps
  have hsmall : ∀ i : Fin B, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L ∈ Icc (0 : ℝ) L₀,
      |planarAllocationDensity P i.val n k L / (n : ℝ) -
        criticalPlanarAllocationDensity P k L| < eps := by
    intro i
    obtain ⟨N, hN⟩ := (eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (fixed_allocation_density_uniform P G i.val k hk L₀ hL₀) eps heps))
    refine ⟨N, fun n hn L hL => ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hN n hn L hL
  choose Ns hNs using hsmall
  let N := B + (k + 3) + ∑ i : Fin B, Ns i
  refine ⟨N, ?_⟩
  intro g hg n hn hd L hL
  have hNB : B ≤ N := by dsimp [N]; omega
  have hNBR : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNB
  by_cases hgb : B ≤ g
  · exact hB g hgb hg n (hNB.trans hn) (by dsimp [N] at hn; omega)
      (hNBR.trans hd) L hL
  · let i : Fin B := ⟨g, by omega⟩
    have hi : Ns i ≤ ∑ i : Fin B, Ns i := Finset.single_le_sum
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hNs i n (by dsimp [N] at hn; omega) L hL

theorem all_genus_allocation_moving_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hgp : ∀ j, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop)
    (k : ℕ) (hk : 2 ≤ k) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (Ls : ℕ → ℝ) (hLs : ∀ j, Ls j ∈ Icc (0 : ℝ) L₀) :
    Tendsto (fun j => planarAllocationDensity P (gs j) (ns j) k (Ls j) / (ns j : ℝ) -
      criticalPlanarAllocationDensity P k (Ls j)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨N, hN⟩ := all_genus_finite_allocation_dense_uniform P G k hk L₀ hL₀ eps heps
  filter_upwards [hn.eventually_ge_atTop N, hd.eventually_ge_atTop (N : ℝ)] with j hj hden
  simpa only [Real.dist_eq, sub_zero] using hN (gs j) (hgp j) (ns j) hj hden (Ls j) (hLs j)

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
