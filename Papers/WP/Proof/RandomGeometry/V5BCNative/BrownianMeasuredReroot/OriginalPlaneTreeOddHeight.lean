import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddTightness
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeCovariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaatMinimum

/-! A uniform modulus for the original Dyck contour read from the odd bridge. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring

variable {m : ℕ}
local notation "Slot" => Fin (2 * m + 1)
local notation "N" => (2 * m + 1 : ℕ)

private theorem rotated_read (w : OddBridge m) (b i : Slot) :
    bridgeCyclicPrefix (fun j : Slot => w.height j.val) b (b + i) =
      if b.val + i.val < N then w.height (b.val + i.val) - w.height b.val
      else w.height (b.val + i.val - N) - w.height b.val - 1 := by
  unfold bridgeCyclicPrefix
  by_cases h : b.val + i.val < N
  · have he : (b + i).val = b.val + i.val := Nat.mod_eq_of_lt h
    have ho : b ≤ b + i := Fin.le_def.mpr (by rw [he]; omega)
    simp only [ite_eq_left ho, ite_eq_left h, he]
  have he : (b + i).val = b.val + i.val - N := by
    rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have ho : ¬b ≤ b + i := by rw [Fin.le_def, he]; omega
  simp only [ite_eq_right ho, ite_eq_right h, he]

private theorem grid_modulus {L : ℝ} (w : OddBridge m)
    (hw : w.rootedPath.1 ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L)
    (k i j : ℕ) (hij : i ≤ j) (hj : j ≤ N)
    (hgap : (j : ℝ) - i ≤ (N : ℝ) * (1 / 32 : ℝ) ^ k) :
    |ratio m * w.height j - ratio m * w.height i| ≤ 65 * L * (1 / 2 : ℝ) ^ k := by
  have h₀ : 0 < (N : ℝ) := by positivity
  have hi := hij.trans hj
  have hs : |(actualMarkedBridgeArityGridTime hj : ℝ) -
      (actualMarkedBridgeArityGridTime hi : ℝ)| ≤ (1 / 32 : ℝ) ^ k := by
    change |(j : ℝ) / N - (i : ℝ) / N| ≤ _
    rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) h₀.le)]
    exact (div_le_iff₀' h₀).mpr hgap
  have h := actualMarkedArityMesh_modulus hw hL k _ _ hs
  change |actualMarkedWordArityPath w.arityWord _ -
    actualMarkedWordArityPath w.arityWord _| ≤ _ at h
  rw [actualMarkedWordArityPath_grid (Nat.succ_pos _) hj,
    actualMarkedWordArityPath_grid (Nat.succ_pos _) hi, grid_height w j hj, grid_height w i hi] at h
  exact h

theorem dyck_modulus {L : ℝ} (w : OddBridge m)
    (hw : w.rootedPath.1 ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L)
    (k : ℕ) (i j : Slot) (hij : i ≤ j)
    (hgap : (j.val : ℝ) - i.val ≤ (N : ℝ) * (1 / 32 : ℝ) ^ k) :
    |ratio m * planeDyckPrefixHeight (vervaat m w).1.val j.val -
      ratio m * planeDyckPrefixHeight (vervaat m w).1.val i.val| ≤
      130 * L * (1 / 2 : ℝ) ^ k := by
  let b := (vervaat m w).2
  have he (p : Slot) : (planeDyckPrefixHeight (vervaat m w).1.val p.val : ℝ) =
      ((if b.val + p.val < N then w.height (b.val + p.val) - w.height b.val
      else w.height (b.val + p.val - N) - w.height b.val - 1 : ℤ) : ℝ) := by
    rw [← rotated_read w b p, ← show (vervaat m w).2 = b from rfl, ← vervaat_height]
    simp
  rw [he, he]
  have bound (r s : ℕ) (hrs : r ≤ s) (hs : s ≤ N) (hle : s - r ≤ j.val - i.val) :=
    grid_modulus w hw hL k r s hrs hs (by
      refine le_trans ?_ hgap
      rw [← Nat.cast_sub hrs, ← Nat.cast_sub (Fin.le_def.mp hij)]
      exact Nat.cast_le.mpr hle)
  have hpos : 0 ≤ L * (1 / 2 : ℝ) ^ k := by positivity
  by_cases h : b.val + j.val < N
  · rw [ite_eq_left h, ite_eq_left (show b.val + i.val < N by omega)]
    push_cast
    rw [show ratio m * ((w.height (b.val + j.val) : ℝ) - w.height b.val) -
        ratio m * ((w.height (b.val + i.val) : ℝ) - w.height b.val) =
        ratio m * w.height (b.val + j.val) - ratio m * w.height (b.val + i.val) by ring]
    exact (bound _ _ (by omega) (by omega) (by omega)).trans (by linarith)
  rw [ite_eq_right h]
  by_cases g : b.val + i.val < N
  · rw [ite_eq_left g]
    push_cast
    have h₁ := abs_le.mp (bound (b.val + i.val) N (by omega) le_rfl (by omega))
    have h₂ := abs_le.mp (bound 0 (b.val + j.val - N) (by omega) (by omega) (by omega))
    rw [w.prefix_terminal, Int.cast_neg, Int.cast_one] at h₁
    rw [show w.height 0 = 0 by simp [height], Int.cast_zero] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [ite_eq_right g]
  push_cast
  have h₁ := abs_le.mp (bound (b.val + i.val - N) (b.val + j.val - N)
    (by omega) (by omega) (by omega))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
