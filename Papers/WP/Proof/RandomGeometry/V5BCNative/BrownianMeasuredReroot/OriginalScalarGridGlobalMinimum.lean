import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrderedClockPhysicalAnchors

/-! The winning gap of the actual scalar grid contains the true minimum of the same
continuous bridge path. -/

noncomputable section

set_option autoImplicit false

open Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The actual finite compact gaps together cover the entire original clock interval. -/
theorem exists_scalarGridGap_containing (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (t : Iic (scalarGridDuration n Δ)) :
    ∃ i : Fin (n + 1), t.val ∈
      Icc (scalarGridElapsed n Δ i.castSucc) (scalarGridElapsed n Δ i.succ) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have h : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h]
    change t.val ∈ Icc (scalarGridElapsed 0 Δ 0) (scalarGridElapsed 0 Δ (Fin.last 1))
    rw [scalarGridElapsed_zero, scalarGridElapsed_last]
    exact ⟨zero_le, t.property⟩
  | succ n ih =>
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let s := scalarGridDuration n d
    by_cases hs : t.val ≤ s
    · obtain ⟨i, hi⟩ := ih d ⟨t.val, hs⟩
      refine ⟨i.castSucc, ?_⟩
      have h : i.castSucc.succ = i.succ.castSucc := rfl
      rw [h, scalarGridElapsed_prefix, scalarGridElapsed_prefix]
      exact hi
    · refine ⟨Fin.last (n + 1), ?_⟩
      rw [Fin.succ_last, scalarGridElapsed_prefix, scalarGridElapsed_last, scalarGridElapsed_last]
      exact ⟨(lt_of_not_ge hs).le, t.property⟩

/-- If a genuine compact path minimum lies in an original physical gap, its exact
recorded minimum is the original path value there. -/
theorem readScalarBridgeGrid_min_eq_global_at (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (t : Iic (scalarGridDuration n Δ))
    (ht : ∀ s, p t ≤ p s) (i : Fin (n + 1))
    (hi : t.val ∈ Icc (scalarGridElapsed n Δ i.castSucc) (scalarGridElapsed n Δ i.succ)) :
    (readScalarBridgeGrid n Δ p).2.2 i = p t := by
  rw [readScalarBridgeGrid_min_at_original_gap]
  let g := scalarGridGapPath n Δ p i
  have hr := range_scalarGridGapPath n Δ p i
  have hMem : p t ∈ range g := by
    rw [hr]
    exact ⟨t, hi, rfl⟩
  change compactWienerMinimum (Δ i) g = p t
  apply le_antisymm
  · obtain ⟨u, hu⟩ := hMem
    rw [← hu]
    exact (le_compactWienerMinimum (Δ i) g _).mp le_rfl u
  · refine (le_compactWienerMinimum (Δ i) g _).mpr fun u => ?_
    have hgu : g u ∈ range g := ⟨u, rfl⟩
    rw [hr] at hgu
    obtain ⟨s, _, he⟩ := hgu
    rw [← he]
    exact ht s

/-- Actual grid minima are bounded below by a global minimum of the same original path. -/
theorem readScalarBridgeGrid_min_ge_global (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (t : Iic (scalarGridDuration n Δ))
    (ht : ∀ s, p t ≤ p s) (i : Fin (n + 1)) :
    p t ≤ (readScalarBridgeGrid n Δ p).2.2 i := by
  rw [readScalarBridgeGrid_min_at_original_gap]
  exact (le_compactWienerMinimum (Δ i) _ _).mpr fun _ => ht _

/-- For the strict original closed grid with distinct physical gap minima, the unique
winning branch splits the original continuous path at its actual global minimum. -/
theorem readScalarBridgeGrid_winner_at_global (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (t : Iic (scalarGridDuration n Δ))
    (ht : ∀ s, p t ≤ p s)
    (hSupport : discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p) ∈
      ordinaryBridgeCyclicSupport n)
    (hDistinct : Function.Injective (readScalarBridgeGrid n Δ p).2.2) :
    ∃ i : Fin (n + 1),
      t.val ∈ Icc (scalarGridElapsed n Δ i.castSucc) (scalarGridElapsed n Δ i.succ) ∧
      (readScalarBridgeGrid n Δ p).2.2 i = p t ∧
      discardOrdinaryBridgeGridEndpoints n (readScalarBridgeGrid n Δ p) ∈
        ordinaryBridgeWinnerInOrder n (ordinaryBridgeWinnerRotation n i) := by
  obtain ⟨i, hi⟩ := exists_scalarGridGap_containing n Δ t
  have hMin := readScalarBridgeGrid_min_eq_global_at n Δ p t ht i hi
  refine ⟨i, hi, hMin, ?_⟩
  rw [ordinaryBridgeWinnerInOrder_rotation_iff]
  refine ⟨hSupport, fun j hj => ?_⟩
  change (readScalarBridgeGrid n Δ p).2.2 i < (readScalarBridgeGrid n Δ p).2.2 j
  apply lt_of_le_of_ne
  · rw [hMin]
    exact readScalarBridgeGrid_min_ge_global n Δ p t ht j
  · exact fun he => hj (hDistinct he).symm

end WP.V5.Brownian.MeasuredReroot
