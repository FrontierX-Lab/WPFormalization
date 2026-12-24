import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarGridPhysicalMinima

/-! The physical duration-based grid reads the actual ordered sample clock, including
its zero and terminal times. -/

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The actual observed sample times between the two deterministic endpoints. -/
def originalClockFullAnchors (n : ℕ) (T : ℝ) (p : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc p T)

private theorem originalClockFullAnchors_after_origin (n : ℕ) (T : ℝ)
    (p : Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    originalClockFullAnchors (n + 1) T p i.succ = p 0 +
      originalClockFullAnchors n (T - p 0) (fun j => p j.succ - p 0) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [originalClockFullAnchors, Fin.cons_zero, Fin.cons_succ, add_zero]
    change (@Fin.snoc (n + 1) (fun _ => ℝ) p T) ((0 : Fin (n + 1)).castSucc) = _
    rw [Fin.snoc_castSucc]
  · simp only [originalClockFullAnchors, Fin.cons_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      ring
    · have h : k.castSucc.succ = k.succ.castSucc := rfl
      rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
      ring

/-- Each duration used in the native fixed-grid law is the actual difference of
the two consecutive physical sample anchors. -/
theorem originalClockGaps_eq_succ_sub (n : ℕ) (T : ℝ) (p : Fin n → ℝ)
    (i : Fin (n + 1)) :
    originalClockGaps n T p i =
      originalClockFullAnchors n T p i.succ - originalClockFullAnchors n T p i.castSucc := by
  induction n generalizing T with
  | zero =>
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    change T = _ - 0
    rw [sub_zero]
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [originalClockFullAnchors_after_origin]
      change p 0 = p 0 + 0 - 0
      ring
    · have h : j.succ.castSucc = j.castSucc.succ := rfl
      rw [h, originalClockFullAnchors_after_origin, originalClockFullAnchors_after_origin]
      change originalClockGaps n (T - p 0) (fun k => p k.succ - p 0) j = _
      rw [ih]
      ring

/-- Every cumulative duration used by the compact bridge equals the true sampled clock time. -/
theorem scalarGridElapsed_originalClockNNGrid (n : ℕ) {T : ℝ} (hT : 0 < T)
    {p : Fin n → ℝ} (hp : p ∈ originalOrderedClockTimes T n) (i : Fin (n + 2)) :
    (scalarGridElapsed n (originalClockNNGrid n T p) i : ℝ) =
      originalClockFullAnchors n T p i := by
  refine Fin.induction ?_ (fun j hj => ?_) i
  · rw [scalarGridElapsed_zero]
    rfl
  · rw [scalarGridElapsed_succ_sub, NNReal.coe_add, hj]
    have h := originalClockGaps_pos n hT hp j
    change originalClockFullAnchors n T p j.castSucc +
        ((originalClockGaps n T p j).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ h.le, originalClockGaps_eq_succ_sub]
    ring

/-- The native original compact scalar height at a true ordered observation is exactly
the unaltered path evaluated at that physical sample time. -/
theorem readScalarBridgeGrid_originalClock_height (n : ℕ) {T : ℝ} (hT : 0 < T)
    {p : Fin n → ℝ} (hp : p ∈ originalOrderedClockTimes T n)
    (b : C(Iic (scalarGridDuration n (originalClockNNGrid n T p)), ℝ)) (i : Fin (n + 2)) :
    ∃ t : Iic (scalarGridDuration n (originalClockNNGrid n T p)),
      (t.val : ℝ) = originalClockFullAnchors n T p i ∧
        radialGridHeights (n + 1) (readScalarBridgeGrid n (originalClockNNGrid n T p) b) i =
          b t :=
  ⟨scalarGridAnchorTime n (originalClockNNGrid n T p) i,
    scalarGridElapsed_originalClockNNGrid n hT hp i,
    readScalarBridgeGrid_height_at_original_time n _ b i⟩

end WP.V5.Brownian.MeasuredReroot
