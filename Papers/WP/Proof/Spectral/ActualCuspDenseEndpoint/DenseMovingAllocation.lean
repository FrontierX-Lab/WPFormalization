import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.DenseSequentialCoefficient
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.DenseSequentialBoundary
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.FixedGenusAllAllocationMajorant

/-! Finite cap allocations along actual g tending to infinity and n/g
tending to infinity. Both factors use the original WP volumes. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

lemma cusp_root_coefficient_identity (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n k : ℕ)
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.descFactorial k : ℝ) * cuspVolume G g (n - k + 1) /
        ((n : ℝ) * cuspVolume G g n) =
      (realCoeff (iteratedDeriv 1 (Phi P g)) (n - k) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) / (2 * Real.pi ^ 2) ^ (k - 1) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hs : Stable g n := by unfold Stable; omega
  have hsc : Stable g (n - k + 1) := by unfold Stable; omega
  rw [parent_coefficient_geometric P G g n hn hs]
  have hc := parent_coefficient_geometric P G g (n - k + 1) (by omega) hsc
  simp only [Nat.add_sub_cancel] at hc
  rw [hc]
  have hdim : dimension g n = dimension g (n - k + 1) + (k - 1) := by
    unfold dimension; omega
  rw [hdim, pow_add]
  have hV := (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn).ne'
  have hfact : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) =
      (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hkn
    have hnf : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ, Nat.add_sub_cancel]
    rw [hnf] at h
    exact_mod_cast h
  have hp : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hf1 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hV, hp, hnR, hf1, hf2]
  nlinarith [congrArg (fun t : ℝ => t * cuspVolume G g (n - k + 1)) hfact]

theorem sequential_planar_root_prefactor (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hgp : ∀ j, 2 ≤ gs j) (hnp : ∀ j, 2 ≤ ns j)
    (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop) (k : ℕ) (hk : 1 ≤ k)
    (hkn : ∀ j, k ≤ ns j) :
    Tendsto (fun j => ((ns j).descFactorial k : ℝ) * cuspVolume G (gs j) (ns j - k + 1) /
      ((ns j : ℝ) * cuspVolume G (gs j) (ns j))) atTop
        (𝓝 ((xCritical / (2 * Real.pi ^ 2)) ^ (k - 1))) := by
  have ht := (sequential_fixed_coefficient_ratio P gs ns hg hn
    (fun j => by have h := hgp j; omega) hnp hd (k - 1)
    (fun j => by have h := hkn j; omega)).div_const ((2 * Real.pi ^ 2) ^ (k - 1))
  rw [← div_pow] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by
    dsimp only
    rw [cusp_root_coefficient_identity P G _ _ k (hgp j) hk (hkn j)]
    have h := hkn j
    rw [show ns j - 1 - (k - 1) = ns j - k by omega])

end WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
