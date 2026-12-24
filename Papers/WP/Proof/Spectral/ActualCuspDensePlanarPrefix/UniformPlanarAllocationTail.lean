import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.UniformAllCuspCoefficientRatio
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusPlanarTail

/-! Actual ALL-k physical-density majorants and vanishing tails with ONE
cusp threshold for EVERY genus g>=2. The constants are produced from the
uniform local-limit ratio plus a finite fixed-genus patch; no endpoint
mean, genus-uniform boundary asymptotic or desired WP bound is a premise. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

theorem all_positive_genus_allocation_majorant (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g →
      ∀ n : ℕ, N ≤ n → ∀ k : ℕ, 2 ≤ k → k ≤ n → ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ planarAllocationDensity P g n k L / (n : ℝ) ∧
        planarAllocationDensity P g n k L / (n : ℝ) ≤ D * singleCapMajorant P 0 k := by
  have _ := hL₀
  have hxc := Analysis.xCritical_pos_parameter
  obtain ⟨C, hC, N, hN, hr⟩ := all_positive_genus_cusp_coefficient_ratio P G
  let D := (C / ((2 * Real.pi ^ 2) * xCritical)) * Real.exp L₀
  refine ⟨D, by dsimp [D]; positivity, N, hN, ?_⟩
  intro g hg n hn k hk hkn L hL
  have hh := allocation_majorant_of_coefficient_ratio P G g n k hg (hN.trans hn) hk hkn
    L hL.1 C hC (hr g hg n hn k (by omega) hkn)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hw : 0 ≤ primitivePlanarWeight P k := by
    simpa only [show k - 2 + 2 = k by omega] using primitive_planar_weight_nonneg P (k - 2)
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL.2)
    (show 0 ≤ C / ((2 * Real.pi ^ 2) * xCritical) by positivity))
      (mul_nonneg hw (pow_nonneg hxc.le k))
  simpa only [D, singleCapMajorant, ite_eq_left hk, zero_div, Real.exp_zero, one_mul] using hu

theorem all_positive_genus_planar_density_upper (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g →
      ∀ n : ℕ, N ≤ n → ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ planarCutDensity P g n L / (n : ℝ) ∧ planarCutDensity P g n L / (n : ℝ) ≤ C := by
  obtain ⟨D, hD, N, hN, hb⟩ := all_positive_genus_allocation_majorant P G L₀ hL₀
  let B := ∑' k : ℕ, singleCapMajorant P 0 k
  have hB : 0 ≤ B := tsum_nonneg (critical_cap_majorant_nonneg P)
  refine ⟨D * (B + 1), by positivity, N, hN, ?_⟩
  intro g hg n hn L hL
  rw [planarCutDensity_eq_allocation_sum, Finset.sum_div]
  have hpoint (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      0 ≤ (if 2 ≤ k then planarAllocationDensity P g n k L else 0) / (n : ℝ) ∧
      (if 2 ≤ k then planarAllocationDensity P g n k L else 0) / (n : ℝ) ≤
        D * singleCapMajorant P 0 k := by
    by_cases hk2 : 2 ≤ k
    · simp only [ite_eq_left hk2]
      exact hb g hg n hn k hk2
        (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) L hL
    · simp only [ite_eq_right hk2, zero_div]
      exact ⟨le_rfl, mul_nonneg hD.le (critical_cap_majorant_nonneg P k)⟩
  refine ⟨Finset.sum_nonneg (fun k hk => (hpoint k hk).1), ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), D * singleCapMajorant P 0 k :=
      Finset.sum_le_sum (fun k hk => (hpoint k hk).2)
    _ = D * (∑ k ∈ Finset.range (n + 1), singleCapMajorant P 0 k) := (Finset.mul_sum _ _ _).symm
    _ ≤ D * B := mul_le_mul_of_nonneg_left
      ((single_cap_majorant_summable P 0).sum_le_tsum _
        (fun k _ => critical_cap_majorant_nonneg P k)) hD.le
    _ ≤ D * (B + 1) := by nlinarith

theorem all_positive_genus_allocation_tail_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g →
      ∀ n : ℕ, N ≤ n → ∀ K : ℕ, ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ planarAllocationTail P g n K L ∧
          planarAllocationTail P g n K L ≤ D * criticalCapTail P K := by
  obtain ⟨D, hD, N, hN, hb⟩ := all_positive_genus_allocation_majorant P G L₀ hL₀
  refine ⟨D, hD, N, hN, ?_⟩
  intro g hg n hn K L hL
  refine ⟨?_, ?_⟩
  · apply Finset.sum_nonneg
    intro k hk
    split_ifs with h
    · exact (hb g hg n hn k h.2
        (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) L hL).1
    · exact le_rfl
  · calc
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          D * (if K < k then singleCapMajorant P 0 k else 0) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hK : K < k
        · by_cases hk2 : 2 ≤ k
          · simp only [ite_eq_left hK, hk2, and_true]
            exact (hb g hg n hn k hk2
              (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk) L hL).2
          · simp only [hK, hk2, and_false, ite_false, ite_true]
            exact mul_nonneg hD.le (critical_cap_majorant_nonneg P k)
        · simp only [hK, false_and, ite_false, mul_zero, le_refl]
      _ = D * (∑ k ∈ Finset.range (n + 1),
          if K < k then singleCapMajorant P 0 k else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ D * criticalCapTail P K := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply (critical_cap_tail_summable P K).sum_le_tsum
        intro k _
        split_ifs <;> first | exact critical_cap_majorant_nonneg P k | exact le_rfl

theorem all_positive_genus_allocation_tail_uniformly_small (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ N : ℕ, ∀ eps : ℝ, 0 < eps → ∃ K : ℕ, ∀ g : ℕ, 2 ≤ g →
      ∀ n : ℕ, N ≤ n → ∀ L ∈ Icc (0 : ℝ) L₀, planarAllocationTail P g n K L < eps := by
  obtain ⟨D, hD, N, _hN, hb⟩ := all_positive_genus_allocation_tail_bound P G L₀ hL₀
  refine ⟨N, ?_⟩
  intro eps heps
  have ht : Tendsto (fun K => D * criticalCapTail P K) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (critical_cap_tail_tendsto_zero P).const_mul D
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds heps)).exists
  exact ⟨K, fun g hg n hn L hL => (hb g hg n hn K L hL).2.trans_lt hK⟩

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
