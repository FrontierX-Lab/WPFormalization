import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityPath

/-! Exact relation between the original continuous traversal and its two word blocks. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1

private theorem arityRamp_eq_zero {x : ℝ} (hx : x ≤ 0) : actualMarkedArityRamp x = 0 := by
  unfold actualMarkedArityRamp
  rw [max_eq_left hx]
  norm_num

private theorem arityRamp_eq_one {x : ℝ} (hx : 1 ≤ x) : actualMarkedArityRamp x = 1 := by
  unfold actualMarkedArityRamp
  rw [max_eq_right (zero_le_one.trans hx), min_eq_left hx]

/-- The original continuous arity path restricted to its first block
equals the original first-block path with the exact time and height rescaling. -/
theorem actualMarkedWordArityPath_firstBlock (m k : ℕ) (hm : 0 < m)
    (x : Fin (m + k) → ℕ × ℕ) (t u : ArityTime)
    (hu : (m : ℝ) * (u : ℝ) = ((m + k : ℕ) : ℝ) * (t : ℝ)) :
    actualMarkedWordArityPath x t = Real.sqrt (m : ℝ) / Real.sqrt ((m + k : ℕ) : ℝ) *
      actualMarkedWordArityPath (actualMarkedWordPartition m k x).1 u := by
  let N : ℝ := (m + k : ℕ)
  let p := (actualMarkedWordPartition m k x).1
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (by omega : 0 < m + k)
  have hT : N * (t : ℝ) ≤ (m : ℝ) := by
    rw [← hu]
    exact mul_le_of_le_one_right hm'.le u.2.2
  let f (i : Fin (m + k)) :=
    actualMarkedArityRamp (N * (t : ℝ) - (i : ℝ)) * (((x i).1 : ℝ) - 1)
  let g (i : Fin m) :=
    actualMarkedArityRamp ((m : ℝ) * (u : ℝ) - (i : ℝ)) * (((p i).1 : ℝ) - 1)
  have hLeft (i : Fin m) : f (Fin.castAdd k i) = g i := by
    change actualMarkedArityRamp (N * (t : ℝ) - (i : ℝ)) * (((p i).1 : ℝ) - 1) = _
    unfold g
    rw [hu]
  have hRight (i : Fin k) : f (Fin.natAdd m i) = 0 := by
    have hI : (m : ℝ) ≤ (Fin.natAdd m i : ℝ) := by
      exact_mod_cast (by simp [Fin.val_natAdd] : m ≤ (Fin.natAdd m i).val)
    unfold f
    rw [arityRamp_eq_zero (sub_nonpos.mpr (hT.trans hI)), zero_mul]
  change (Real.sqrt N)⁻¹ * (∑ i, f i) =
    Real.sqrt (m : ℝ) / Real.sqrt N * ((Real.sqrt (m : ℝ))⁻¹ * ∑ i, g i)
  rw [Fin.sum_univ_add]
  simp only [hLeft, hRight, Finset.sum_const_zero, add_zero]
  field_simp [(Real.sqrt_pos.2 hm').ne', (Real.sqrt_pos.2 hN).ne']

/-- The last block has its original marked arity path, with its physical
starting height given by the final value of the first block. -/
theorem actualMarkedWordArityPath_lastBlock (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (x : Fin (m + k) → ℕ × ℕ) (t u : ArityTime)
    (hu : (k : ℝ) * (u : ℝ) = ((m + k : ℕ) : ℝ) * (t : ℝ) - (m : ℝ)) :
    actualMarkedWordArityPath x t = Real.sqrt (m : ℝ) / Real.sqrt ((m + k : ℕ) : ℝ) *
        actualMarkedWordArityPath (actualMarkedWordPartition m k x).1 ⟨1, by simp⟩ +
      Real.sqrt (k : ℝ) / Real.sqrt ((m + k : ℕ) : ℝ) *
        actualMarkedWordArityPath (actualMarkedWordPartition m k x).2 u := by
  let N : ℝ := (m + k : ℕ)
  let p := (actualMarkedWordPartition m k x).1
  let q := (actualMarkedWordPartition m k x).2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (by omega : 0 < m + k)
  have hT : (m : ℝ) ≤ N * (t : ℝ) := by
    have h := mul_nonneg hk'.le u.2.1
    rw [hu] at h
    linarith
  let f (i : Fin (m + k)) :=
    actualMarkedArityRamp (N * (t : ℝ) - (i : ℝ)) * (((x i).1 : ℝ) - 1)
  let g (i : Fin m) := (((p i).1 : ℝ) - 1)
  let h (i : Fin k) :=
    actualMarkedArityRamp ((k : ℝ) * (u : ℝ) - (i : ℝ)) * (((q i).1 : ℝ) - 1)
  have hOne (i : Fin m) : 1 ≤ (m : ℝ) - (i : ℝ) := by
    have hi : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith
  have hLeft (i : Fin m) : f (Fin.castAdd k i) = g i := by
    change actualMarkedArityRamp (N * (t : ℝ) - (i : ℝ)) * g i = g i
    rw [arityRamp_eq_one ((hOne i).trans (sub_le_sub_right hT _)), one_mul]
  have hRight (i : Fin k) : f (Fin.natAdd m i) = h i := by
    change actualMarkedArityRamp (N * (t : ℝ) - (Fin.natAdd m i : ℝ)) *
      (((q i).1 : ℝ) - 1) = _
    unfold h
    rw [hu]
    simp only [N, Fin.val_natAdd, Nat.cast_add, sub_sub]
  have hL : actualMarkedWordArityPath p ⟨1, by simp⟩ = (Real.sqrt (m : ℝ))⁻¹ * ∑ i, g i := by
    change (Real.sqrt (m : ℝ))⁻¹ *
      ∑ i : Fin m, actualMarkedArityRamp ((m : ℝ) * 1 - (i : ℝ)) * g i = _
    simp only [mul_one, fun i : Fin m => arityRamp_eq_one (hOne i), one_mul]
  change (Real.sqrt N)⁻¹ * (∑ i, f i) =
    Real.sqrt (m : ℝ) / Real.sqrt N * actualMarkedWordArityPath p ⟨1, by simp⟩ +
      Real.sqrt (k : ℝ) / Real.sqrt N * ((Real.sqrt (k : ℝ))⁻¹ * ∑ i, h i)
  rw [Fin.sum_univ_add, hL]
  simp only [hLeft, hRight]
  field_simp [(Real.sqrt_pos.2 hm').ne', (Real.sqrt_pos.2 hk').ne', (Real.sqrt_pos.2 hN).ne']

end WP.V5.Brownian.BC.OrdinaryOffspring
