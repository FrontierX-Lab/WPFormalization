import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalOrdinaryBridgeGridDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeGridCyclicWinnerLaw

/-! Put the original signed grid density into the product coordinates of its
physical gaps, retaining the support condition for each actual minimum. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- Original heights including the two prescribed scalar bridge endpoints. -/
def originalScalarGridFullHeights (n : ℕ) (x y : ℝ)
    (p : OrdinaryBridgeClosedGrid n) : Fin (n + 2) → ℝ :=
  Fin.cons x (Fin.snoc p.1 y)

/-- Every actual signed minimum lies below both of its physical endpoint heights. -/
def originalScalarGridSupport (n : ℕ) (x y : ℝ) :
    Set (OrdinaryBridgeClosedGrid n) :=
  {p | ∀ i : Fin (n + 1), p.2 i < min
    (originalScalarGridFullHeights n x y p i.castSucc)
    (originalScalarGridFullHeights n x y p i.succ)}

/-- Physical contour gap length from its actual endpoints and minimum. -/
def originalScalarGridGapLengths (n : ℕ) (x y : ℝ)
    (p : OrdinaryBridgeClosedGrid n) (i : Fin (n + 1)) : ℝ :=
  originalScalarGridFullHeights n x y p i.castSucc +
    originalScalarGridFullHeights n x y p i.succ - 2 * p.2 i

private theorem originalScalarGridFullHeights_append_left (n : ℕ) (x y z m : ℝ)
    (p : OrdinaryBridgeClosedGrid n) (i : Fin (n + 2)) :
    originalScalarGridFullHeights (n + 1) x y (appendOrdinaryBridgeGrid n (p, z, m))
        i.castSucc =
      originalScalarGridFullHeights n x z p i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have hj : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hj]
    unfold originalScalarGridFullHeights
    simp only [Fin.cons_succ, Fin.snoc_castSucc]
    rfl

private theorem originalScalarGridFullHeights_last (n : ℕ) (x y : ℝ)
    (p : OrdinaryBridgeClosedGrid n) :
    originalScalarGridFullHeights n x y p (Fin.last (n + 1)) = y := by
  rw [← Fin.succ_last n, originalScalarGridFullHeights]
  rw [Fin.cons_succ, Fin.snoc_last]

private theorem appendOrdinaryBridgeGrid_exists (n : ℕ) (p : OrdinaryBridgeClosedGrid (n + 1)) :
    ∃ (q : OrdinaryBridgeClosedGrid n) (z m : ℝ), p =
      appendOrdinaryBridgeGrid n (q, z, m) := by
  refine ⟨(fun i => p.1 i.castSucc, fun i => p.2 i.castSucc),
    p.1 (Fin.last n), p.2 (Fin.last (n + 1)), ?_⟩
  apply Prod.ext <;> funext i
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [appendOrdinaryBridgeGrid]
    · change p.1 j.castSucc =
        (@Fin.snoc n (fun _ => ℝ) (fun k => p.1 k.castSucc) (p.1 (Fin.last n))) j.castSucc
      rw [Fin.snoc_castSucc]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [appendOrdinaryBridgeGrid]
    · change p.2 j.castSucc =
        (@Fin.snoc (n + 1) (fun _ => ℝ) (fun k => p.2 k.castSucc) (p.2 (Fin.last (n + 1))))
          j.castSucc
      rw [Fin.snoc_castSucc]

private theorem originalScalarGridSupport_append (n : ℕ) (x y z m : ℝ)
    (p : OrdinaryBridgeClosedGrid n) :
    appendOrdinaryBridgeGrid n (p, z, m) ∈ originalScalarGridSupport (n + 1) x y ↔
      p ∈ originalScalarGridSupport n x z ∧ m < min z y := by
  let q := appendOrdinaryBridgeGrid n (p, z, m)
  let H := originalScalarGridFullHeights (n + 1) x y q
  let K (i : Fin (n + 2)) : Prop := q.2 i < min (H i.castSucc) (H i.succ)
  change (∀ i, K i) ↔ _
  rw [Fin.forall_fin_succ']
  have hInner (j : Fin (n + 1)) : j.castSucc.succ = j.succ.castSucc := rfl
  have hi (j : Fin (n + 1)) : K j.castSucc ↔ p.2 j < min
      (originalScalarGridFullHeights n x z p j.castSucc)
      (originalScalarGridFullHeights n x z p j.succ) := by
    unfold K H q
    rw [hInner, originalScalarGridFullHeights_append_left,
      originalScalarGridFullHeights_append_left]
    simp only [appendOrdinaryBridgeGrid, Fin.snoc_castSucc]
  have hl : K (Fin.last (n + 1)) ↔ m < min z y := by
    unfold K H q
    rw [Fin.succ_last, originalScalarGridFullHeights_last,
      originalScalarGridFullHeights_append_left, originalScalarGridFullHeights_last]
    simp only [appendOrdinaryBridgeGrid, Fin.snoc_last]
  simp only [hi, hl, originalScalarGridSupport, mem_ofPred_eq]

private theorem originalScalarGridGapLengths_append_inner (n : ℕ) (x y z m : ℝ)
    (p : OrdinaryBridgeClosedGrid n) (i : Fin (n + 1)) :
    originalScalarGridGapLengths (n + 1) x y (appendOrdinaryBridgeGrid n (p, z, m))
        i.castSucc =
      originalScalarGridGapLengths n x z p i := by
  have hi : i.castSucc.succ = i.succ.castSucc := rfl
  unfold originalScalarGridGapLengths
  rw [hi, originalScalarGridFullHeights_append_left, originalScalarGridFullHeights_append_left]
  simp only [appendOrdinaryBridgeGrid, Fin.snoc_castSucc]

private theorem originalScalarGridGapLengths_append_last (n : ℕ) (x y z m : ℝ)
    (p : OrdinaryBridgeClosedGrid n) :
    originalScalarGridGapLengths (n + 1) x y (appendOrdinaryBridgeGrid n (p, z, m))
        (Fin.last (n + 1)) =
      z + y - 2 * m := by
  rw [originalScalarGridGapLengths, Fin.succ_last, originalScalarGridFullHeights_last,
    originalScalarGridFullHeights_append_left, originalScalarGridFullHeights_last]
  simp only [appendOrdinaryBridgeGrid, Fin.snoc_last]

/-- The exact physical product density vanishes off the strict minimum support. -/
theorem ordinaryBridgeGridWeight_eq_physicalGapProduct (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0)
    (x y : ℝ) (p : OrdinaryBridgeClosedGrid n) :
    ordinaryBridgeGridWeight n Δ x y p =
      (originalScalarGridSupport n x y).indicator
        (fun q => ∏ i, ENNReal.ofReal (contourGapDensity (Δ i)
          (originalScalarGridGapLengths n x y q i))) p := by
  induction n generalizing x y with
  | zero =>
    have hp : p ∈ originalScalarGridSupport 0 x y ↔ p.2 0 < min x y := by
      change (∀ i : Fin 1, _) ↔ _
      constructor
      · intro h
        exact h 0
      · intro h i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact h
    rw [ordinaryBridgeGridWeight]
    by_cases hm : p.2 0 < min x y
    · rw [Set.indicator_of_mem (hp.mpr hm), Fin.prod_univ_one]
      change (Iio (min x y)).indicator _ (p.2 0) = _
      rw [Set.indicator_of_mem (show _ ∈ Iio _ from hm)]
      rfl
    · rw [Set.indicator_of_notMem (fun h => hm (hp.mp h))]
      change (Iio (min x y)).indicator _ (p.2 0) = 0
      rw [Set.indicator_of_notMem (show _ ∉ Iio _ from hm)]
  | succ n ih =>
    obtain ⟨q, z, m, rfl⟩ := appendOrdinaryBridgeGrid_exists n p
    let d : Fin (n + 1) → ℝ≥0 := fun i => Δ i.castSucc
    let t := Δ (Fin.last (n + 1))
    rw [ordinaryBridgeGridWeight_append, ih d x z q]
    have hp := originalScalarGridSupport_append n x y z m q
    by_cases hq : q ∈ originalScalarGridSupport n x z
    · rw [Set.indicator_of_mem hq]
      by_cases hm : m < min z y
      · rw [Set.indicator_of_mem (hp.mpr ⟨hq, hm⟩),
          Fin.prod_univ_castSucc (fun i : Fin (n + 2) => ENNReal.ofReal
            (contourGapDensity (Δ i)
              (originalScalarGridGapLengths (n + 1) x y
                (appendOrdinaryBridgeGrid n (q, z, m)) i)))]
        simp_rw [originalScalarGridGapLengths_append_inner,
          originalScalarGridGapLengths_append_last]
        change (∏ i, ENNReal.ofReal (contourGapDensity (d i)
          (originalScalarGridGapLengths n x z q i))) *
            (Iio (min z y)).indicator _ m = _
        rw [Set.indicator_of_mem (show _ ∈ Iio _ from hm)]
      · rw [Set.indicator_of_notMem (fun h => hm (hp.mp h).2)]
        change _ * (Iio (min z y)).indicator _ m = _
        rw [Set.indicator_of_notMem (show _ ∉ Iio _ from hm), mul_zero]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hp.mp h).1), zero_mul]

end WP.V5.Brownian.MeasuredReroot
