import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridAnchorRotation

/-! The rotated finite anchor and minimum data satisfy the same strict
physical inequalities as the original grid. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- Every actual minimum is strictly positive and below both endpoint
heights of its physical gap. -/
def contourGridAnchorSupport (n : ℕ) : Set (ContourGridAnchorData n) :=
  {p | ∀ i : Fin (n + 1), 0 < p.2.2 i ∧
      p.2.2 i < min (contourGridHeights n p i.castSucc) (contourGridHeights n p i.succ)}

theorem measurableSet_contourGridAnchorSupport (n : ℕ) :
    MeasurableSet (contourGridAnchorSupport n) := by
  have hMeas (i : Fin (n + 2)) :
      Measurable (fun p : ContourGridAnchorData n => contourGridHeights n p i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [contourGridHeights, Fin.cons_zero] using
        (measurable_fst : Measurable (Prod.fst : ContourGridAnchorData n → ℝ))
    · change Measurable (fun p : ContourGridAnchorData n => p.2.1 j)
      exact (measurable_pi_apply j).comp
        (measurable_snd.fst : Measurable (fun p : ContourGridAnchorData n => p.2.1))
  have h : contourGridAnchorSupport n = ⋂ i : Fin (n + 1),
      {p : ContourGridAnchorData n | 0 < p.2.2 i ∧
        p.2.2 i < min (contourGridHeights n p i.castSucc) (contourGridHeights n p i.succ)} := by
    ext p
    simp only [contourGridAnchorSupport, mem_ofPred_eq, mem_iInter]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  have hMin : Measurable (fun p : ContourGridAnchorData n => p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact (measurableSet_lt measurable_const hMin).inter
    (measurableSet_lt hMin ((hMeas i.castSucc).min (hMeas i.succ)))

private theorem contourGridRunningMinimum_zero (n : ℕ) (p : ContourGridAnchorData n) :
    contourGridRunningMinimum n p 0 = p.2.2 0 := by
  unfold contourGridRunningMinimum
  rw [contourRunningMinimum_zero]
  rfl

private theorem contourGridRunningMinimum_succ (n : ℕ) (p : ContourGridAnchorData n) (i : Fin n) :
    contourGridRunningMinimum n p i.succ =
      min (contourGridRunningMinimum n p i.castSucc) (p.2.2 i.succ) := by
  unfold contourGridRunningMinimum
  rw [contourRunningMinimum_succ]
  rfl

private theorem contourGridRunningMinimum_le_first (n : ℕ) (p : ContourGridAnchorData n)
    (i : Fin (n + 1)) : contourGridRunningMinimum n p i ≤ p.2.2 0 := by
  induction i using Fin.induction with
  | zero => rw [contourGridRunningMinimum_zero]
  | succ i ih =>
    rw [contourGridRunningMinimum_succ]
    exact (min_le_left _ _).trans ih

private theorem contourGridRunningMinimum_le_minimum (n : ℕ) (p : ContourGridAnchorData n)
    (i : Fin (n + 1)) : contourGridRunningMinimum n p i ≤ p.2.2 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [contourGridRunningMinimum_zero]
  · rw [contourGridRunningMinimum_succ]
    exact min_le_right _ _

/-- The exact finite contour transport carries actual strictly
admissible data into the same physical support. -/
theorem rotateContourGridAnchors_mem_support (n : ℕ) (p : ContourGridAnchorData n)
    (hp : p ∈ contourGridAnchorSupport n) :
    rotateContourGridAnchors n p ∈ contourGridAnchorSupport n := by
  let b := contourGridRunningMinimum n p
  have hx0 : p.2.2 0 < p.1 := (hp 0).2.trans_le (min_le_left _ _)
  have hbx (i : Fin (n + 1)) : b i < p.1 :=
    (contourGridRunningMinimum_le_first n p i).trans_lt hx0
  have hby (i : Fin (n + 1)) : b i < p.2.1 i :=
    (contourGridRunningMinimum_le_minimum n p i).trans_lt ((hp i).2.trans_le (min_le_right _ _))
  have hNext (i : Fin n) : p.2.2 i.succ < min (p.2.1 i.castSucc) (p.2.1 i.succ) := by
    have hCast : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    simpa only [contourGridHeights, hCast, Fin.cons_succ] using (hp i.succ).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [rotateContourGridAnchors_minimum_last, rotateContourGridAnchors_height, Fin.succ_last,
      rotateContourGridAnchors_height_last]
    change 0 < p.1 - b (Fin.last n) ∧
      p.1 - b (Fin.last n) < min (p.1 + p.2.1 (Fin.last n) - 2 * b (Fin.last n)) p.1
    have hb0 : 0 < b (Fin.last n) := by
      have hPositive (j : Fin (n + 1)) : 0 < b j := by
        induction j using Fin.induction with
        | zero =>
          change 0 < contourGridRunningMinimum n p 0
          rw [contourGridRunningMinimum_zero]
          exact (hp 0).1
        | succ j ih =>
          change 0 < contourGridRunningMinimum n p j.succ
          rw [contourGridRunningMinimum_succ]
          exact lt_min ih (hp j.succ).1
      exact hPositive _
    exact ⟨sub_pos.mpr (hbx _), lt_min (by linarith only [hby (Fin.last n)])
      (sub_lt_self _ hb0)⟩
  · have hCast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [hCast, rotateContourGridAnchors_minimum, rotateContourGridAnchors_height,
      rotateContourGridAnchors_height]
    change 0 < p.1 - (b j.castSucc + b j.succ - p.2.2 j.succ) ∧
      p.1 - (b j.castSucc + b j.succ - p.2.2 j.succ) <
        min (p.1 + p.2.1 j.castSucc - 2 * b j.castSucc)
          (p.1 + p.2.1 j.succ - 2 * b j.succ)
    have hbStep : b j.succ = min (b j.castSucc) (p.2.2 j.succ) :=
      contourGridRunningMinimum_succ n p j
    have hl := (hNext j).trans_le (min_le_left _ _)
    have hr := (hNext j).trans_le (min_le_right _ _)
    rw [hbStep]
    rcases le_total (b j.castSucc) (p.2.2 j.succ) with hj | hj
    · rw [min_eq_left hj]
      exact ⟨by linarith only [hbx j.castSucc, hj],
        lt_min (by linarith only [hl]) (by linarith only [hr])⟩
    · rw [min_eq_right hj]
      exact ⟨by linarith only [hbx j.castSucc],
        lt_min (by linarith only [hby j.castSucc]) (by linarith only [hr, hj])⟩

/-- The same support is recovered from the rotated coordinates.
Reading the minima backwards recovers each running minimum as a maximum. -/
theorem rotateContourGridAnchors_mem_support_iff (n : ℕ) (p : ContourGridAnchorData n) :
    rotateContourGridAnchors n p ∈ contourGridAnchorSupport n ↔ p ∈ contourGridAnchorSupport n := by
  refine ⟨?_, rotateContourGridAnchors_mem_support n p⟩
  intro hq
  let q := rotateContourGridAnchors n p
  let b := contourGridRunningMinimum n p
  let z (i : Fin n) := p.1 - q.2.2 i.castSucc
  have hStep (i : Fin n) : b i.succ = min (b i.castSucc) (p.2.2 i.succ) :=
    contourGridRunningMinimum_succ n p i
  have hMin (i : Fin n) : q.2.2 i.castSucc =
      p.1 - (b i.castSucc + b i.succ - p.2.2 i.succ) :=
    rotateContourGridAnchors_minimum n p i
  have hZ (i : Fin n) : z i = b i.castSucc + b i.succ - p.2.2 i.succ := by
    change p.1 - q.2.2 i.castSucc = _
    rw [hMin]
    ring
  have hBack (i : Fin n) : b i.castSucc = max (b i.succ) (z i) := by
    rw [hZ, hStep]
    rcases le_total (b i.castSucc) (p.2.2 i.succ) with hi | hi
    · rw [min_eq_left hi, max_eq_left (by linarith only [hi])]
    · rw [min_eq_right hi, max_eq_right (by linarith only [hi])]
      ring
  have hLast : q.2.2 (Fin.last n) = p.1 - b (Fin.last n) :=
    rotateContourGridAnchors_minimum_last n p
  have hLastPos : 0 < b (Fin.last n) := by
    have h := (hq (Fin.last n)).2.trans_le (min_le_right _ _)
    change q.2.2 (Fin.last n) < contourGridHeights n q (Fin.last n).succ at h
    rw [Fin.succ_last, hLast, rotateContourGridAnchors_height_last] at h
    linarith only [h]
  have hBounds (i : Fin (n + 1)) : 0 < b i ∧ b i < p.1 := by
    induction i using Fin.reverseInduction with
    | last =>
      have h := (hq (Fin.last n)).1
      change 0 < q.2.2 (Fin.last n) at h
      rw [hLast] at h
      exact ⟨hLastPos, by linarith only [h]⟩
    | cast i ih =>
      have h : 0 < q.2.2 i.castSucc := (hq i.castSucc).1
      rw [hBack]
      exact ⟨ih.1.trans_le (le_max_left _ _), max_lt ih.2 (sub_lt_self _ h)⟩
  have hOriginalHeight (i : Fin (n + 1)) : b i < p.2.1 i := by
    have hLower : p.1 - b i < contourGridHeights n q i.castSucc := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [← hLast]
        exact (hq (Fin.last n)).2.trans_le (min_le_left _ _)
      · have hDom : z j ≤ b j.castSucc := by rw [hBack]; exact le_max_right _ _
        have hLe : p.1 - b j.castSucc ≤ q.2.2 j.castSucc := by
          change p.1 - q.2.2 j.castSucc ≤ b j.castSucc at hDom
          linarith only [hDom]
        exact hLe.trans_lt ((hq j.castSucc).2.trans_le (min_le_left _ _))
    rw [rotateContourGridAnchors_height] at hLower
    linarith only [hLower]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0 < p.2.2 0 ∧ p.2.2 0 < min p.1 (p.2.1 0)
    have h0 : b 0 = p.2.2 0 := contourGridRunningMinimum_zero n p
    rw [← h0]
    exact ⟨(hBounds 0).1, lt_min (hBounds 0).2 (hOriginalHeight 0)⟩
  · have hCast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
    simp only [contourGridHeights, hCast, Fin.cons_succ]
    have hDom : z j ≤ b j.castSucc := by rw [hBack]; exact le_max_right _ _
    rw [hZ] at hDom
    have hLeft := (hq j.castSucc).2.trans_le (min_le_left _ _)
    change q.2.2 j.castSucc < contourGridHeights n q j.castSucc.castSucc at hLeft
    rw [hMin, rotateContourGridAnchors_height] at hLeft
    have hMono : b j.succ ≤ b j.castSucc := by rw [hStep]; exact min_le_left _ _
    refine ⟨by linarith only [hDom, (hBounds j.succ).1], lt_min ?_ ?_⟩
    · linarith only [hLeft, hMono]
    · rcases le_total (b j.castSucc) (p.2.2 j.succ) with hj | hj
      · have hRight := (hq j.castSucc).2.trans_le (min_le_right _ _)
        change q.2.2 j.castSucc < contourGridHeights n q (j.castSucc).succ at hRight
        rw [← hCast, hMin, rotateContourGridAnchors_height] at hRight
        change p.1 - (b j.castSucc + b j.succ - p.2.2 j.succ) <
          p.1 + p.2.1 j.succ - 2 * b j.succ at hRight
        rw [hStep, min_eq_left hj] at hRight
        linarith only [hRight]
      · have hB := hStep j
        rw [min_eq_right hj] at hB
        rw [← hB]
        exact hOriginalHeight j.succ

end WP.V5.Brownian.MeasuredReroot
