import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarGridPhysicalTimes

/-! The actual compact source interval used by every original scalar-grid minimum. -/

noncomputable section

set_option autoImplicit false

open Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- Read the unaltered original path over one original physical gap. -/
def scalarGridGapPath (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (i : Fin (n + 1)) : C(Iic (Δ i), ℝ) :=
  p.comp ⟨fun u => ⟨scalarGridElapsed n Δ i.castSucc + u.val, by
    rw [mem_Iic]
    calc
      scalarGridElapsed n Δ i.castSucc + u.val ≤ scalarGridElapsed n Δ i.castSucc + Δ i :=
        add_le_add le_rfl u.property
      _ = scalarGridElapsed n Δ i.succ := (scalarGridElapsed_succ_sub n Δ i).symm
      _ ≤ _ := scalarGridElapsed_le_duration n Δ i.succ⟩, by fun_prop⟩

private theorem scalarGridGapPath_zero (Δ : Fin 1 → ℝ≥0)
    (p : C(Iic (scalarGridDuration 0 Δ), ℝ)) :
    scalarGridGapPath 0 Δ p 0 = p := by
  ext u
  apply congrArg p
  apply Subtype.ext
  change scalarGridElapsed 0 Δ 0 + u.val = u.val
  rw [scalarGridElapsed_zero, zero_add]

private theorem scalarGridGapPath_last (n : ℕ) (Δ : Fin (n + 2) → ℝ≥0)
    (p : C(Iic (scalarGridDuration (n + 1) Δ), ℝ)) :
    scalarGridGapPath (n + 1) Δ p (Fin.last (n + 1)) =
      compactRadialGap (scalarGridDuration n (fun i => Δ i.castSucc))
        (Δ (Fin.last (n + 1))) p := by
  ext u
  apply congrArg p
  apply Subtype.ext
  change scalarGridElapsed (n + 1) Δ (Fin.last (n + 1)).castSucc + u.val =
    scalarGridDuration n (fun i => Δ i.castSucc) + u.val
  rw [scalarGridElapsed_prefix, scalarGridElapsed_last]

private theorem scalarGridGapPath_prefix (n : ℕ) (Δ : Fin (n + 2) → ℝ≥0)
    (p : C(Iic (scalarGridDuration (n + 1) Δ), ℝ)) (i : Fin (n + 1)) :
    scalarGridGapPath n (fun k => Δ k.castSucc)
      (restrictRadialPrefix (scalarGridDuration n (fun k => Δ k.castSucc))
        (Δ (Fin.last (n + 1))) p) i =
      scalarGridGapPath (n + 1) Δ p i.castSucc := by
  ext u
  change p ⟨scalarGridElapsed n (fun k => Δ k.castSucc) i.castSucc + u.val, _⟩ =
    p ⟨scalarGridElapsed (n + 1) Δ i.castSucc.castSucc + u.val, _⟩
  apply congrArg p
  apply Subtype.ext
  change scalarGridElapsed n (fun k => Δ k.castSucc) i.castSucc + u.val =
    scalarGridElapsed (n + 1) Δ i.castSucc.castSucc + u.val
  rw [scalarGridElapsed_prefix]

/-- Every finite-grid minimum is the true compact minimum in its original physical gap. -/
theorem readScalarBridgeGrid_min_at_original_gap (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (i : Fin (n + 1)) :
    (readScalarBridgeGrid n Δ p).2.2 i =
      compactWienerMinimum (Δ i) (scalarGridGapPath n Δ p i) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rw [scalarGridGapPath_zero, readScalarBridgeGrid]
    simp only [appendRadialGridGap, ← Fin.last_zero, Fin.snoc_last]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [readScalarBridgeGrid]
      change (@Fin.snoc (n + 1) (fun _ => ℝ) _ _) (Fin.last (n + 1)) = _
      rw [Fin.snoc_last, scalarGridGapPath_last]
    · rw [readScalarBridgeGrid]
      change (@Fin.snoc (n + 1) (fun _ => ℝ) _ _) j.castSucc = _
      rw [Fin.snoc_castSucc, ih, scalarGridGapPath_prefix]

/-- The actual range of the local compact gap path equals the values of the original
path between the two corresponding physical anchor times. -/
theorem range_scalarGridGapPath (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (i : Fin (n + 1)) :
    range (scalarGridGapPath n Δ p i) =
      p '' {t | t.val ∈ Icc (scalarGridElapsed n Δ i.castSucc) (scalarGridElapsed n Δ i.succ)} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    let a := scalarGridElapsed n Δ i.castSucc
    let b := scalarGridElapsed n Δ i.succ
    have hb : a + Δ i = b := (scalarGridElapsed_succ_sub n Δ i).symm
    have h : a + u.val ≤ b := by rw [← hb]; gcongr; exact u.property
    refine ⟨⟨a + u.val, h.trans (scalarGridElapsed_le_duration n Δ i.succ)⟩, ?_, rfl⟩
    exact ⟨le_add_of_nonneg_right u.val.prop, h⟩
  · rintro ⟨t, ht, rfl⟩
    let a := scalarGridElapsed n Δ i.castSucc
    have ha : a ≤ t.val := ht.1
    have hu : t.val - a ≤ Δ i := by
      rw [tsub_le_iff_right]
      rw [add_comm, ← scalarGridElapsed_succ_sub n Δ i]
      exact ht.2
    refine ⟨⟨t.val - a, hu⟩, ?_⟩
    apply congrArg p
    apply Subtype.ext
    change a + (t.val - a) = t.val
    exact add_tsub_cancel_of_le ha

end WP.V5.Brownian.MeasuredReroot
