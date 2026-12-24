import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

/-! The ancestral cut on the original two-sided lifetime separates the
central time window from its two higher-lifetime tails. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private theorem planeLifetimeInterval_comm (x y : ℝ) : planeLifetimeInterval x y = planeLifetimeInterval y x := by
  simp only [planeLifetimeInterval, mul_comm x y, uIcc_comm x y, min_comm x y, max_comm x y]

private theorem right_mem_planeLifetimeInterval (x y : ℝ) : y ∈ planeLifetimeInterval x y := by
  unfold planeLifetimeInterval
  split
  · exact right_mem_uIcc
  · rcases le_total y x with h | h
    · exact Or.inl (le_min h le_rfl)
    · exact Or.inr (max_le h le_rfl)

private theorem planeTreeSame_comm (X : C(ℝ, ℝ)) (x y : ℝ) : planeTreeSame X x y ↔ planeTreeSame X y x := by
  change (X x + X y - 2 * sInf (X '' planeLifetimeInterval x y) = 0) ↔
    X y + X x - 2 * sInf (X '' planeLifetimeInterval y x) = 0
  rw [planeLifetimeInterval_comm x y, add_comm (X x) (X y)]

private theorem tail_of_not_mem_Icc {l r y : ℝ} (hy : y ∉ Icc l r) : y < l ∨ r < y := by
  rcases lt_or_ge y l with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge fun hr => hy ⟨h, hr⟩)

private theorem planeTreeSame_stays_in_window (X : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) (hHeight : X l = X r)
    (hTail : ∀ u, u < l ∨ r < u → X l < X u) (x y : ℝ) (hSame : planeTreeSame X x y)
    (hx : x ∈ Icc l r) : y ∈ Icc l r := by
  by_contra hy
  have hY := tail_of_not_mem_Icc hy
  have hCut : ∃ u ∈ planeLifetimeInterval x y, X u = X l := by
    unfold planeLifetimeInterval
    split_ifs with hSign
    · rcases hY with h | h
      · rw [uIcc_of_ge (h.le.trans hx.1)]
        exact ⟨l, ⟨h.le, hx.1⟩, rfl⟩
      · rw [uIcc_of_le (hx.2.trans h.le)]
        exact ⟨r, ⟨hx.2, h.le⟩, hHeight.symm⟩
    · rcases hY with h | h
      · have hyNeg := h.trans_le hl
        have hxPos : 0 < x := lt_of_not_ge fun hn => hSign (mul_nonneg_of_nonpos_of_nonpos hn hyNeg.le)
        rw [max_eq_left (hyNeg.le.trans hxPos.le)]
        exact ⟨r, Or.inr hx.2, hHeight.symm⟩
      · have hyPos := hr.trans_lt h
        have hxNeg : x < 0 := lt_of_not_ge fun hn => hSign (mul_nonneg hn hyPos.le)
        rw [min_eq_left (hxNeg.le.trans hyPos.le)]
        exact ⟨l, Or.inl hx.1, rfl⟩
  obtain ⟨u, hu, hEq⟩ := hCut
  have hBdd (a b : ℝ) : BddBelow (X '' planeLifetimeInterval a b) := ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hX v⟩
  have hInf := csInf_le (hBdd x y) ⟨u, hu, hEq⟩
  have hxMem : x ∈ planeLifetimeInterval x y := by
    rw [planeLifetimeInterval_comm x y]
    exact right_mem_planeLifetimeInterval y x
  have hEnd := csInf_le (hBdd x y) ⟨x, hxMem, rfl⟩
  change X x + X y - 2 * sInf (X '' planeLifetimeInterval x y) = 0 at hSame
  linarith only [hInf, hEnd, hSame, hTail y hY]

private theorem abs_label_sub_le_intervalLabelCost (Z : C(ℝ, ℝ)) (x y : ℝ) :
    |Z x - Z y| ≤ intervalLabelCost Z x y := by
  have hBdd := (isCompact_uIcc.image Z.continuous : IsCompact (Z '' uIcc x y)).bddBelow
  have hx := csInf_le hBdd ⟨x, left_mem_uIcc, rfl⟩
  have hy := csInf_le hBdd ⟨y, right_mem_uIcc, rfl⟩
  change |Z x - Z y| ≤ Z x + Z y - 2 * sInf (Z '' uIcc x y)
  rw [abs_le]
  exact ⟨by linarith only [hx], by linarith only [hy]⟩

private theorem planeCost_of_crossing_cut (Z : C(ℝ, ℝ)) {l r : ℝ} (hLow : Z l = Z r)
    (x y : ℝ) (hx : x ∈ Icc l r) (hy : y ∉ Icc l r) :
    max (Z x - Z l) 0 ≤ intervalLabelCost Z x y := by
  have hBdd := (isCompact_uIcc.image Z.continuous : IsCompact (Z '' uIcc x y)).bddBelow
  have hMin : sInf (Z '' uIcc x y) ≤ Z l := by
    rcases tail_of_not_mem_Icc hy with h | h
    · rw [uIcc_of_ge (h.le.trans hx.1)] at hBdd ⊢
      exact csInf_le hBdd ⟨l, ⟨h.le, hx.1⟩, rfl⟩
    · rw [uIcc_of_le (hx.2.trans h.le)] at hBdd ⊢
      exact csInf_le hBdd ⟨r, ⟨hx.2, h.le⟩, hLow.symm⟩
  have hEnd := csInf_le hBdd ⟨y, right_mem_uIcc, rfl⟩
  refine max_le ?_ (intervalLabelCost_nonneg Z Z.continuous x y)
  change Z x - Z l ≤ Z x + Z y - 2 * sInf (Z '' uIcc x y)
  linarith only [hMin, hEnd]

private theorem planeContourTest_dist_le (X Z : C(ℝ, ℝ)) (f : ℝ → ℝ)
    (hTree : ∀ x y, planeTreeSame X x y → f x = f y)
    (hLabel : ∀ x y, dist (f x) (f y) ≤ intervalLabelCost Z x y) (s t : ℝ) :
    dist (f s) (f t) ≤ dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) := by
  let m : PseudoEMetricSpace ℝ := PseudoEMetricSpace.induced f inferInstance
  have hTree' (x y : ℝ) (h : planeTreeSame X x y) : @edist _ m.toEDist x y = 0 := by
    change edist (f x) (f y) = 0
    rw [hTree x y h, edist_self]
  have hLeg (x y : ℝ) : @edist _ m.toEDist x y ≤ planeCost Z x y := by
    change edist (f x) (f y) ≤ ENNReal.ofReal (intervalLabelCost Z x y)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hLabel x y)
  have hBound := le_chainEDistance (planeTreeSame X) (planeCost Z) m hTree' hLeg s t
  have hFinite : chainEDistance (planeTreeSame X) (planeCost Z) s t ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost _ _ s t).trans_lt ENNReal.ofReal_lt_top)
  have hDist := ENNReal.toReal_mono hFinite hBound
  change (edist (f s) (f t)).toReal ≤ dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) at hDist
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hDist

/-- The plane quotient distance into either excluded tail is bounded from
below by the original label difference from the common ancestor cut. -/
theorem planeCode_dist_lower_of_low_cut (X Z : C(ℝ, ℝ)) (hX : ∀ u, 0 ≤ X u)
    {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) (hHeight : X l = X r)
    (hTail : ∀ u, u < l ∨ r < u → X l < X u)
    (hLow : Z l = Z r) (hTreeLabels : ∀ x y, planeTreeSame X x y → Z x = Z y)
    (s t : ℝ) (hs : s ∈ Icc l r) (ht : t ∉ Icc l r) :
    Z s - Z l ≤ dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) := by
  let f (x : ℝ) := if x ∈ Icc l r then max (Z x - Z l) 0 else 0
  have hR (x y : ℝ) (h : planeTreeSame X x y) : f x = f y := by
    have hSide : x ∈ Icc l r ↔ y ∈ Icc l r :=
      ⟨planeTreeSame_stays_in_window X hX hl hr hHeight hTail x y h,
        planeTreeSame_stays_in_window X hX hl hr hHeight hTail y x ((planeTreeSame_comm X x y).mp h)⟩
    simp only [f, hSide, hTreeLabels x y h]
  have hLeg (x y : ℝ) : dist (f x) (f y) ≤ intervalLabelCost Z x y := by
    by_cases hx : x ∈ Icc l r <;> by_cases hy : y ∈ Icc l r
    · have hMax : LipschitzWith 1 (fun v : ℝ => max v 0) := LipschitzWith.id.max_const 0
      have h := hMax.dist_le_mul (Z x - Z l) (Z y - Z l)
      simp only [NNReal.coe_one, one_mul, dist_sub_right] at h
      simpa only [f, ite_eq_left hx, ite_eq_left hy] using h.trans (by rw [Real.dist_eq]; exact abs_label_sub_le_intervalLabelCost Z x y)
    · simpa only [f, ite_eq_left hx, ite_eq_right hy, Real.dist_eq, sub_zero,
        abs_of_nonneg (le_max_right (Z x - Z l) 0)] using planeCost_of_crossing_cut Z hLow x y hx hy
    · have h := planeCost_of_crossing_cut Z hLow y x hy hx
      have hComm : intervalLabelCost Z y x = intervalLabelCost Z x y := by
        change Z y + Z x - 2 * sInf (Z '' uIcc y x) = Z x + Z y - 2 * sInf (Z '' uIcc x y)
        rw [uIcc_comm y x, add_comm (Z y) (Z x)]
      rw [hComm] at h
      simpa only [f, ite_eq_right hx, ite_eq_left hy, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (le_max_right (Z y - Z l) 0)] using h
    · simpa only [f, ite_eq_right hx, ite_eq_right hy, dist_self] using intervalLabelCost_nonneg Z Z.continuous x y
  have hDist := planeContourTest_dist_le X Z f hR hLeg s t
  have hBound : max (Z s - Z l) 0 ≤ dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) := by
    simpa only [f, ite_eq_left hs, ite_eq_right ht, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_max_right (Z s - Z l) 0)] using hDist
  exact (le_max_left _ _).trans hBound

/-- The original plane labels are 1-Lipschitz in the plane quotient distance. -/
theorem abs_label_sub_le_planeCode_dist (X Z : C(ℝ, ℝ))
    (hTreeLabels : ∀ x y, planeTreeSame X x y → Z x = Z y) (s t : ℝ) :
    |Z s - Z t| ≤ dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) := by
  rw [← Real.dist_eq]
  exact planeContourTest_dist_le X Z Z hTreeLabels
    (fun x y => by rw [Real.dist_eq]; exact abs_label_sub_le_intervalLabelCost Z x y) s t

end WP.V5.Brownian.TangentCoding
