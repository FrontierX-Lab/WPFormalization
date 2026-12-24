import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrdinaryGridLaw

/-! The actual physical time of every observed height in the original scalar
bridge grid, before any law of the observations is used. -/

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The total of the original physical durations strictly preceding an observed anchor. -/
def scalarGridElapsed (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) (i : Fin (n + 2)) : ℝ≥0 :=
  ∑ k : Fin (n + 1), if k.val < i.val then Δ k else 0

theorem scalarGridElapsed_le_duration (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (i : Fin (n + 2)) : scalarGridElapsed n Δ i ≤ scalarGridDuration n Δ := by
  rw [scalarGridDuration_eq_sum, scalarGridElapsed]
  exact Finset.sum_le_sum fun k _ => by split <;> simp

/-- The actual compact source time of an original scalar bridge observation. -/
def scalarGridAnchorTime (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (i : Fin (n + 2)) : Iic (scalarGridDuration n Δ) :=
  ⟨scalarGridElapsed n Δ i, scalarGridElapsed_le_duration n Δ i⟩

theorem scalarGridElapsed_zero (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) :
    scalarGridElapsed n Δ 0 = 0 := by simp [scalarGridElapsed]

theorem scalarGridElapsed_last (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) :
    scalarGridElapsed n Δ (Fin.last (n + 1)) = scalarGridDuration n Δ := by
  rw [scalarGridElapsed, scalarGridDuration_eq_sum]
  exact Finset.sum_congr rfl fun k _ => ite_eq_left k.isLt

theorem scalarGridElapsed_prefix (n : ℕ) (Δ : Fin (n + 2) → ℝ≥0) (i : Fin (n + 2)) :
    scalarGridElapsed (n + 1) Δ i.castSucc =
      scalarGridElapsed n (fun k => Δ k.castSucc) i := by
  unfold scalarGridElapsed
  rw [Fin.sum_univ_castSucc]
  have hLast : ¬(Fin.last (n + 1)).val < i.castSucc.val := by
    change ¬n + 1 < i.val
    omega
  rw [ite_eq_right hLast, add_zero]
  rfl

theorem scalarGridElapsed_succ_sub (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (i : Fin (n + 1)) :
    scalarGridElapsed n Δ i.succ = scalarGridElapsed n Δ i.castSucc + Δ i := by
  have h (k : Fin (n + 1)) :
      (if k.val < i.succ.val then Δ k else 0) =
        (if k.val < i.castSucc.val then Δ k else 0) + (if k = i then Δ i else 0) := by
    by_cases hk : k = i
    · subst k
      simp
    · have hk' : k.val ≠ i.val := fun h => hk (Fin.ext h)
      have he : k.val < i.succ.val ↔ k.val < i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [he, ite_eq_right hk, add_zero]
  unfold scalarGridElapsed
  simp_rw [h, Finset.sum_add_distrib]
  simp

private theorem scalarGridHeight_append_castSucc (n : ℕ)
    (p : RadialGridData n × (ℝ × ℝ)) (i : Fin (n + 1)) :
    radialGridHeights (n + 1) (appendRadialGridGap n p) i.castSucc =
      radialGridHeights n p.1 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have hc : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hc, radialGridHeights, Fin.cons_succ, radialGridHeights, Fin.cons_succ]
    change (@Fin.snoc n (fun _ => ℝ) p.1.2.1 p.2.1) j.castSucc = p.1.2.1 j
    rw [Fin.snoc_castSucc]

private theorem scalarGridHeight_append_last (n : ℕ) (p : RadialGridData n × (ℝ × ℝ)) :
    radialGridHeights (n + 1) (appendRadialGridGap n p) (Fin.last (n + 1)) = p.2.1 := by
  rw [← Fin.succ_last, radialGridHeights, Fin.cons_succ]
  change (@Fin.snoc n (fun _ => ℝ) p.1.2.1 p.2.1) (Fin.last n) = _
  rw [Fin.snoc_last]

/-- Every height returned by the genuine original scalar grid readout is evaluated
at its actual cumulative physical time on the same compact source path. -/
theorem readScalarBridgeGrid_height_at_original_time (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (p : C(Iic (scalarGridDuration n Δ), ℝ)) (i : Fin (n + 2)) :
    radialGridHeights (n + 1) (readScalarBridgeGrid n Δ p) i =
      p (scalarGridAnchorTime n Δ i) := by
  induction n with
  | zero =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [readScalarBridgeGrid, scalarGridHeight_append_last]
      apply congrArg p
      exact Subtype.ext (scalarGridElapsed_last 0 Δ).symm
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [readScalarBridgeGrid, scalarGridHeight_append_castSucc]
      change p ⟨0, _⟩ = p (scalarGridAnchorTime 0 Δ 0)
      congr 1
      exact Subtype.ext (scalarGridElapsed_zero 0 Δ).symm
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [readScalarBridgeGrid, scalarGridHeight_append_last]
      apply congrArg p
      exact Subtype.ext (scalarGridElapsed_last (n + 1) Δ).symm
    · rw [readScalarBridgeGrid, scalarGridHeight_append_castSucc, ih]
      change p ⟨scalarGridElapsed n (fun k => Δ k.castSucc) j, _⟩ =
        p (scalarGridAnchorTime (n + 1) Δ j.castSucc)
      congr 1
      exact Subtype.ext (scalarGridElapsed_prefix n Δ j).symm

end WP.V5.Brownian.MeasuredReroot
