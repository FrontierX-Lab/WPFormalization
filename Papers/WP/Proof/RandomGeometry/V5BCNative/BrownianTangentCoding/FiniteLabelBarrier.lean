import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowLabelMatch

/-! Low labels at the two representatives of a contour cut prevent a
short quotient chain from entering the higher-lifetime interval. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private def outsideContourArc (T s t : ℝ) : Set ℝ := Icc 0 (min s t) ∪ Icc (max s t) T

private def contourArcsMinimum (T : ℝ) (z : C(ℝ, ℝ)) (s t : ℝ) : ℝ :=
  max (sInf (z '' uIcc s t)) (sInf (z '' outsideContourArc T s t))

private theorem min_contour_arcs_le_endpoint {T : ℝ} (z : C(ℝ, ℝ)) (s t : Icc 0 T) :
    contourArcsMinimum T z s t ≤ z s := by
  have hOut : (s : ℝ) ∈ outsideContourArc T s t := by
    rcases le_total (s : ℝ) t with h | h
    · exact Or.inl ⟨s.property.1, le_min le_rfl h⟩
    · exact Or.inr ⟨max_le le_rfl h, s.property.2⟩
  exact max_le
    (csInf_le (isCompact_uIcc.image z.continuous).bddBelow ⟨s, left_mem_uIcc, rfl⟩)
    (csInf_le ((isCompact_Icc.union isCompact_Icc).image z.continuous).bddBelow ⟨s, hOut, rfl⟩)

private theorem contourArcsMinimum_comm (T : ℝ) (z : C(ℝ, ℝ)) (s t : ℝ) :
    contourArcsMinimum T z s t = contourArcsMinimum T z t s := by
  simp only [contourArcsMinimum, outsideContourArc, uIcc_comm s t, min_comm s t, max_comm s t]

private theorem circleLabelCost_comm {T : ℝ} (z : C(ℝ, ℝ)) (s t : Icc 0 T) :
    circleLabelCost T z s t = circleLabelCost T z t s := by
  change z s + z t - 2 * contourArcsMinimum T z s t = z t + z s - 2 * contourArcsMinimum T z t s
  rw [contourArcsMinimum_comm T z s t, add_comm (z s) (z t)]

private theorem abs_label_sub_le_circleLabelCost {T : ℝ} (z : C(ℝ, ℝ)) (s t : Icc 0 T) :
    |z s - z t| ≤ circleLabelCost T z s t := by
  have hs := min_contour_arcs_le_endpoint z s t
  have ht := min_contour_arcs_le_endpoint z t s
  rw [contourArcsMinimum_comm T z t s] at ht
  change |z s - z t| ≤ z s + z t - 2 * contourArcsMinimum T z s t
  rw [abs_le]
  exact ⟨by linarith only [hs], by linarith only [ht]⟩

private theorem finiteContourTest_dist_le {T : ℝ} (e z : C(ℝ, ℝ)) (f : Icc 0 T → ℝ)
    (hTree : ∀ x y, finiteTreeSame T e x y → f x = f y)
    (hLabel : ∀ x y, dist (f x) (f y) ≤ circleLabelCost T z x y) (s t : Icc 0 T) :
    dist (f s) (f t) ≤ dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) := by
  let m : PseudoEMetricSpace (Icc 0 T) := PseudoEMetricSpace.induced f inferInstance
  have hTree' (x y : Icc 0 T) (h : finiteTreeSame T e x y) : @edist _ m.toEDist x y = 0 := by
    change edist (f x) (f y) = 0
    rw [hTree x y h, edist_self]
  have hLabel' (x y : Icc 0 T) : @edist _ m.toEDist x y ≤ finiteCost T z x y := by
    change edist (f x) (f y) ≤ ENNReal.ofReal (circleLabelCost T z x y)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hLabel x y)
  have hLimit := le_chainEDistance (finiteTreeSame T e) (finiteCost T z) m hTree' hLabel' s t
  have hFinite : chainEDistance (finiteTreeSame T e) (finiteCost T z) s t ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost _ _ s t).trans_lt ENNReal.ofReal_lt_top)
  have hDist := ENNReal.toReal_mono hFinite hLimit
  change (edist (f s) (f t)).toReal ≤ dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) at hDist
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hDist

/-- The original label is a Lipschitz function of the finite quotient point. -/
theorem abs_label_sub_le_finiteCode_dist {T : ℝ} (e z : C(ℝ, ℝ))
    (hTreeLabels : ∀ x y, finiteTreeSame T e x y → z x = z y) (s t : Icc 0 T) :
    |z s - z t| ≤ dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) := by
  rw [← Real.dist_eq]
  exact finiteContourTest_dist_le e z (fun x => z x) hTreeLabels
    (fun x y => by rw [Real.dist_eq]; exact abs_label_sub_le_circleLabelCost z x y) s t

private theorem finiteTreeSame_comm {T : ℝ} (e : C(ℝ, ℝ)) (s t : Icc 0 T) :
    finiteTreeSame T e s t ↔ finiteTreeSame T e t s := by
  change (e s + e t - 2 * sInf (e '' uIcc (s : ℝ) t) = 0) ↔
    e t + e s - 2 * sInf (e '' uIcc (t : ℝ) s) = 0
  rw [uIcc_comm (s : ℝ) (t : ℝ), add_comm (e s) (e t)]

private theorem finiteTreeSame_stays_inside_cut {T : ℝ} (e : C(ℝ, ℝ)) (l r : Icc 0 T)
    (hHeight : e l = e r) (hAbove : ∀ u ∈ Ioo (l : ℝ) r, e l < e u)
    (s t : Icc 0 T) (hTree : finiteTreeSame T e s t) (hs : (s : ℝ) ∈ Ioo (l : ℝ) r) :
    (t : ℝ) ∈ Ioo (l : ℝ) r := by
  by_contra ht
  have hAt : ∃ u ∈ uIcc (s : ℝ) (t : ℝ), e u = e l := by
    rcases le_or_gt (t : ℝ) l with h | h
    · rw [uIcc_of_ge (h.trans hs.1.le)]
      exact ⟨l, ⟨h, hs.1.le⟩, rfl⟩
    · have h' : (r : ℝ) ≤ t := le_of_not_gt fun h' => ht ⟨h, h'⟩
      rw [uIcc_of_le (hs.2.le.trans h')]
      exact ⟨r, ⟨hs.2.le, h'⟩, hHeight.symm⟩
  obtain ⟨u, hu, hEq⟩ := hAt
  have hBdd := (isCompact_uIcc.image e.continuous : IsCompact (e '' uIcc (s : ℝ) t)).bddBelow
  have hInf := csInf_le hBdd ⟨u, hu, hEq⟩
  have hEnd := csInf_le hBdd ⟨(t : ℝ), right_mem_uIcc, rfl⟩
  change e s + e t - 2 * sInf (e '' uIcc (s : ℝ) t) = 0 at hTree
  linarith only [hInf, hEnd, hTree, hAbove s hs]

private theorem circleCost_of_crossing_cut {T : ℝ} (z : C(ℝ, ℝ)) (l r : Icc 0 T)
    (hLow : z l = z r) (s t : Icc 0 T) (hs : (s : ℝ) ∉ Ioo (l : ℝ) r)
    (ht : (t : ℝ) ∈ Ioo (l : ℝ) r) : max (z s - z l) 0 ≤ circleLabelCost T z s t := by
  have hCompact : IsCompact (outsideContourArc T (s : ℝ) t) := isCompact_Icc.union isCompact_Icc
  have hInner : BddBelow (z '' uIcc (s : ℝ) t) := (isCompact_uIcc.image z.continuous).bddBelow
  have hOut : BddBelow (z '' outsideContourArc T (s : ℝ) t) := (hCompact.image z.continuous).bddBelow
  have hMin : contourArcsMinimum T z s t ≤ z l := by
    apply max_le
    · rcases le_or_gt (s : ℝ) l with h | h
      · apply csInf_le hInner
        exact ⟨l, (uIcc_of_le (h.trans ht.1.le)).symm ▸ ⟨h, ht.1.le⟩, rfl⟩
      · have h' : (r : ℝ) ≤ s := le_of_not_gt fun h' => hs ⟨h, h'⟩
        apply csInf_le hInner
        exact ⟨r, (uIcc_of_ge (ht.2.le.trans h')).symm ▸ ⟨ht.2.le, h'⟩, hLow.symm⟩
    · rcases le_or_gt (s : ℝ) l with h | h
      · apply csInf_le hOut
        have hMax : max (s : ℝ) (t : ℝ) ≤ r := max_le (h.trans (ht.1.le.trans ht.2.le)) ht.2.le
        exact ⟨r, Or.inr ⟨hMax, r.property.2⟩, hLow.symm⟩
      · apply csInf_le hOut
        exact ⟨l, Or.inl ⟨l.property.1, le_min h.le ht.1.le⟩, rfl⟩
  have hEnd := min_contour_arcs_le_endpoint z t s
  rw [contourArcsMinimum_comm T z t s] at hEnd
  refine max_le ?_ (circleLabelCost_nonneg T z z.continuous s t)
  change z s - z l ≤ z s + z t - 2 * contourArcsMinimum T z s t
  linarith only [hMin, hEnd]

/-- A low common label at the two endpoints of a higher-lifetime contour
interval bounds from below the actual quotient distance into that interval. -/
theorem finiteCode_dist_lower_of_low_cut {T : ℝ} (e z : C(ℝ, ℝ)) (l r : Icc 0 T)
    (hHeight : e l = e r) (hAbove : ∀ u ∈ Ioo (l : ℝ) r, e l < e u)
    (hLow : z l = z r) (hTreeLabels : ∀ x y, finiteTreeSame T e x y → z x = z y)
    (s t : Icc 0 T) (hs : (s : ℝ) ∉ Ioo (l : ℝ) r) (ht : (t : ℝ) ∈ Ioo (l : ℝ) r) :
    z s - z l ≤ dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) := by
  let f (x : Icc 0 T) := if (x : ℝ) ∈ Ioo (l : ℝ) r then 0 else max (z x - z l) 0
  have hTree (x y : Icc 0 T) (h : finiteTreeSame T e x y) : f x = f y := by
    have hSide : (x : ℝ) ∈ Ioo (l : ℝ) r ↔ (y : ℝ) ∈ Ioo (l : ℝ) r :=
      ⟨finiteTreeSame_stays_inside_cut e l r hHeight hAbove x y h,
        finiteTreeSame_stays_inside_cut e l r hHeight hAbove y x ((finiteTreeSame_comm e x y).mp h)⟩
    simp only [f, hSide, hTreeLabels x y h]
  have hMax : LipschitzWith 1 (fun x : ℝ => max x 0) :=
    LipschitzWith.id.max_const 0
  have hLabel (x y : Icc 0 T) : dist (f x) (f y) ≤ circleLabelCost T z x y := by
    by_cases hx : (x : ℝ) ∈ Ioo (l : ℝ) r <;> by_cases hy : (y : ℝ) ∈ Ioo (l : ℝ) r
    · simpa only [f, ite_eq_left hx, ite_eq_left hy, dist_self] using circleLabelCost_nonneg T z z.continuous x y
    · have h := circleCost_of_crossing_cut z l r hLow y x hy hx
      rw [circleLabelCost_comm z y x] at h
      simpa only [f, ite_eq_left hx, ite_eq_right hy, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (le_max_right (z y - z l) 0)] using h
    · simpa only [f, ite_eq_right hx, ite_eq_left hy, Real.dist_eq, sub_zero,
        abs_of_nonneg (le_max_right (z x - z l) 0)] using circleCost_of_crossing_cut z l r hLow x y hx hy
    · have h := hMax.dist_le_mul (z x - z l) (z y - z l)
      simp only [NNReal.coe_one, one_mul, dist_sub_right] at h
      simpa only [f, ite_eq_right hx, ite_eq_right hy] using h.trans (by
        rw [Real.dist_eq]
        exact abs_label_sub_le_circleLabelCost z x y)
  have hDist := finiteContourTest_dist_le e z f hTree hLabel s t
  have hClipped : max (z s - z l) 0 ≤ dist (finiteCodeProjection T e z s) (finiteCodeProjection T e z t) := by
    simpa only [f, ite_eq_right hs, ite_eq_left ht, Real.dist_eq, sub_zero,
      abs_of_nonneg (le_max_right (z s - z l) 0)] using hDist
  exact (le_max_left _ _).trans hClipped

/-- The original finite-ball preimages stay in the two end windows when
the contained low ancestor cutoff separates the middle contour interval. -/
theorem finiteBallPreimages_in_endWindows_of_low_cut {T a b : ℝ} (hT : 0 ≤ T)
    (e z : C(ℝ, ℝ)) (l r : Icc 0 T) (ha : (l : ℝ) ≤ a) (hb : b ≤ r)
    (hHeight : e l = e r) (hAbove : ∀ u ∈ Ioo (l : ℝ) r, e l < e u)
    (hLow : z l = z r) (hTreeLabels : ∀ x y, finiteTreeSame T e x y → z x = z y)
    (radius : ℝ≥0) (hCut : (radius : ℝ) < z 0 - z l) :
    let p := realFiniteCodeProjection T hT e z
    ∀ t ∈ Icc 0 T, p t ∈ closedBall (p 0) (radius : ℝ) → t ∈ finiteEndWindows T a b := by
  intro p t ht hBall
  rcases le_or_gt t a with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · refine Or.inr ⟨?_, ht.2⟩
    by_contra! htB
    let root : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
    let u : Icc (0 : ℝ) T := ⟨t, ht⟩
    have hOut : (root : ℝ) ∉ Ioo (l : ℝ) r := fun hx => (not_lt_of_ge l.property.1) hx.1
    have hIn : (u : ℝ) ∈ Ioo (l : ℝ) r := ⟨ha.trans_lt h, htB.trans_le hb⟩
    have hBound := finiteCode_dist_lower_of_low_cut e z l r hHeight hAbove hLow hTreeLabels root u hOut hIn
    have hBallD : dist (p 0) (p t) ≤ radius := by simpa only [dist_comm] using mem_closedBall.mp hBall
    change dist (finiteCodeProjection T e z (clampedFiniteTime T hT (root : ℝ)))
      (finiteCodeProjection T e z (clampedFiniteTime T hT (u : ℝ))) ≤ radius at hBallD
    rw [clampedFiniteTime_mem T hT root, clampedFiniteTime_mem T hT u] at hBallD
    exact (not_le_of_gt hCut) (hBound.trans hBallD)

/-- In the short chains of CLG (13), the low label between the large
windows forces the original label cost to use the arc of formula (10). -/
theorem finiteCost_eq_windowLabelCost_of_short_leg {T c d radius : ℝ}
    (hRadius : 0 < radius) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ T) (z : C(ℝ, ℝ))
    (hDeep : ∃ u ∈ Icc c d, z u ≤ -10 * radius)
    (s t : Icc 0 T) (hs : (s : ℝ) ∈ finiteEndWindows T c d) (ht : (t : ℝ) ∈ finiteEndWindows T c d)
    (hsLabel : -(7 / 2) * radius ≤ z s) (htLabel : -(7 / 2) * radius ≤ z t)
    (hShort : circleLabelCost T z s t < (5 / 2) * radius) :
    finiteCost T z s t = windowLabelCost T c z s t := by
  obtain ⟨u, hu, huz⟩ := hDeep
  let inner := uIcc (s : ℝ) (t : ℝ)
  let outer := outsideContourArc T (s : ℝ) (t : ℝ)
  have hInner := (isCompact_uIcc.image z.continuous : IsCompact (z '' inner)).bddBelow
  have hOuter := ((isCompact_Icc.union isCompact_Icc).image z.continuous : IsCompact (z '' outer)).bddBelow
  change z s + z t - 2 * max (sInf (z '' inner)) (sInf (z '' outer)) < (5 / 2) * radius at hShort
  by_cases hSide : ((s : ℝ) ≤ c ∧ (t : ℝ) ≤ c) ∨ (c < (s : ℝ) ∧ c < (t : ℝ))
  · have huOuter : u ∈ outer := by
      rcases hSide with h | h
      · exact Or.inr ⟨(max_le h.1 h.2).trans hu.1, hu.2.trans hd⟩
      · have hRight (x : Icc 0 T) (hx : (x : ℝ) ∈ finiteEndWindows T c d) (hc : c < (x : ℝ)) :
            d ≤ (x : ℝ) := by
          rcases hx with hx | hx
          · exact False.elim ((not_lt_of_ge hx.2) hc)
          · exact hx.1
        exact Or.inl ⟨hc.trans hu.1,
          hu.2.trans (le_min (hRight s hs h.1) (hRight t ht h.2))⟩
    have hLow : sInf (z '' outer) ≤ z u := csInf_le hOuter ⟨u, huOuter, rfl⟩
    have hArc : sInf (z '' outer) ≤ sInf (z '' inner) := le_of_not_gt fun hWrong => by
      rw [max_eq_right hWrong.le] at hShort
      linarith only [hShort, hsLabel, htLabel, hLow, huz, hRadius]
    rw [windowLabelCost, windowLabelArc, ite_eq_left hSide]
    change ENNReal.ofReal (z s + z t - 2 * max (sInf (z '' inner)) (sInf (z '' outer))) = _
    rw [max_eq_left hArc]
  · have huInner : u ∈ inner := by
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact False.elim (hSide (Or.inl ⟨hs.2, ht.2⟩))
      · rw [show inner = Icc (s : ℝ) (t : ℝ) from uIcc_of_le (hs.2.trans (hcd.le.trans ht.1))]
        exact ⟨hs.2.trans hu.1, hu.2.trans ht.1⟩
      · rw [show inner = Icc (t : ℝ) (s : ℝ) from uIcc_of_ge (ht.2.trans (hcd.le.trans hs.1))]
        exact ⟨ht.2.trans hu.1, hu.2.trans hs.1⟩
      · exact False.elim (hSide (Or.inr ⟨hcd.trans_le hs.1, hcd.trans_le ht.1⟩))
    have hLow : sInf (z '' inner) ≤ z u := csInf_le hInner ⟨u, huInner, rfl⟩
    have hArc : sInf (z '' inner) ≤ sInf (z '' outer) := le_of_not_gt fun hWrong => by
      rw [max_eq_left hWrong.le] at hShort
      linarith only [hShort, hsLabel, htLabel, hLow, huz, hRadius]
    rw [windowLabelCost, windowLabelArc, ite_eq_right hSide]
    change ENNReal.ofReal (z s + z t - 2 * max (sInf (z '' inner)) (sInf (z '' outer))) = _
    rw [max_eq_right hArc]
    rfl

end WP.V5.Brownian.TangentCoding
