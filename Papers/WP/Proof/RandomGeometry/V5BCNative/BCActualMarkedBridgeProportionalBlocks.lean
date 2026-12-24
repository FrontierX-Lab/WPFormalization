import Mathlib.Analysis.SpecificLimits.Basic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeBlockGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockKernel

/-! Macroscopic consecutive blocks with the actual finite integer traversal lengths. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The actual integer number of original consecutive vertices assigned to a time interval. -/
def actualMarkedBridgeProportionalLength (n : ℕ) (a : ℝ) : ℕ := ⌊a * (n : ℝ)⌋₊

/-- Residual original vertices carry the exact terminal conditioning. -/
def actualMarkedBridgeProportionalTerminal {r : ℕ} (n : ℕ) (a : Fin r → ℝ) : ℕ :=
  n - ∑ j, actualMarkedBridgeProportionalLength n (a j)

theorem actualMarkedBridgeProportionalLength_ratio_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (actualMarkedBridgeProportionalLength n a : ℝ) / n) atTop (𝓝 a) :=
  (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop

theorem actualMarkedBridgeProportionalLength_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => actualMarkedBridgeProportionalLength n a) atTop atTop := by
  apply tendsto_nat_floor_atTop.comp
  exact (tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop

private theorem length_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (actualMarkedBridgeProportionalLength n a : ℝ) ≤ a * n :=
  Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _))

/-- The rounded original blocks and remainder use exactly the original full word. -/
theorem actualMarkedBridgeProportionalLength_sum_add_terminal {r : ℕ}
    (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) (n : ℕ) :
    (∑ j, actualMarkedBridgeProportionalLength n (a j)) +
        actualMarkedBridgeProportionalTerminal n a = n := by
  have h : ((∑ j, actualMarkedBridgeProportionalLength n (a j) : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ j, a j * (n : ℝ) := Finset.sum_le_sum fun j _ => length_le (ha j) n
      _ = (∑ j, a j) * (n : ℝ) := (Finset.sum_mul ..).symm
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg n)
  have hn : ∑ j, actualMarkedBridgeProportionalLength n (a j) ≤ n := by exact_mod_cast h
  unfold actualMarkedBridgeProportionalTerminal
  omega

private theorem terminal_ratio_eq {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hA : ∑ j, a j ≤ 1) {n : ℕ} (hn : 0 < n) :
    (actualMarkedBridgeProportionalTerminal n a : ℝ) / n =
      1 - ∑ j, (actualMarkedBridgeProportionalLength n (a j) : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h := congrArg (fun m : ℕ => (m : ℝ)) (actualMarkedBridgeProportionalLength_sum_add_terminal
    a ha hA n)
  push_cast at h
  rw [← Finset.sum_div]
  field_simp [hn']
  linarith

theorem actualMarkedBridgeProportionalTerminal_ratio_tendsto {r : ℕ}
    (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) :
    Tendsto (fun n : ℕ => (actualMarkedBridgeProportionalTerminal n a : ℝ) / n) atTop
      (𝓝 (1 - ∑ j, a j)) := by
  have hT := tendsto_finsetSum Finset.univ (fun j _ =>
    actualMarkedBridgeProportionalLength_ratio_tendsto (ha j))
  apply (tendsto_const_nhds.sub hT).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (terminal_ratio_eq a ha hA hn).symm

/-- A positive terminal time proportion gives a uniform lower bound on its original length. -/
theorem actualMarkedBridgeProportionalTerminal_lower {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j ≤ 1) (n : ℕ) :
    (1 - ∑ j, a j) * (n : ℝ) ≤ (actualMarkedBridgeProportionalTerminal n a : ℝ) := by
  have h := congrArg (fun m : ℕ => (m : ℝ))
    (actualMarkedBridgeProportionalLength_sum_add_terminal a ha hA n)
  push_cast at h
  have hSum : ∑ j, (actualMarkedBridgeProportionalLength n (a j) : ℝ) ≤
      (∑ j, a j) * (n : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => length_le (ha j) n
  rw [sub_mul, one_mul]
  linarith

theorem actualMarkedBridgeProportionalTerminal_tendsto_atTop {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∑ j, a j < 1) :
    Tendsto (fun n : ℕ => actualMarkedBridgeProportionalTerminal n a) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have h := (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hA)).2
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  exact tendsto_atTop_mono (actualMarkedBridgeProportionalTerminal_lower a ha hA.le) h

end WP.V5.Brownian.BC.OrdinaryOffspring
