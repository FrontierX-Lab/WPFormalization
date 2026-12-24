import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneWindowChainRestriction

/-! The actual last-exit ancestor windows for the two halves of the
original Brownian-plane lifetime, as used in Curien–Le Gall Lemma 5(ii). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Metric Filter
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The leftmost time at the specified lifetime level. -/
def planeAncestorLeft (X : C(ℝ, ℝ)) (level : ℝ) : ℝ :=
  sInf (Iic 0 ∩ X ⁻¹' {level})

/-- The rightmost time at the specified lifetime level. -/
def planeAncestorRight (X : C(ℝ, ℝ)) (level : ℝ) : ℝ :=
  sSup (Ici 0 ∩ X ⁻¹' {level})

/-- The two actual last-exit times exist and the lifetime is higher on
both tails outside them. -/
theorem planeAncestorCut_spec (X : C(ℝ, ℝ)) (hX0 : X 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop) {level : ℝ} (hLevel : 0 ≤ level) :
    let l := planeAncestorLeft X level
    let r := planeAncestorRight X level
    l ≤ 0 ∧ 0 ≤ r ∧ X l = level ∧ X r = level ∧ ∀ u, u < l ∨ r < u → level < X u := by
  intro l r
  obtain ⟨L, hL⟩ := eventually_atBot.1 (tendsto_atTop.1 hBot (level + 1))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_atTop.1 hTop (level + 1))
  let leftSet := Iic 0 ∩ X ⁻¹' ({level} : Set ℝ)
  let rightSet := Ici 0 ∩ X ⁻¹' ({level} : Set ℝ)
  have hClosed : IsClosed (X ⁻¹' ({level} : Set ℝ)) := isClosed_singleton.preimage X.continuous
  have hLeftCompact : IsCompact leftSet := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Iic.inter hClosed) (s := Icc L 0) ?_
    rintro t ⟨ht, hValue⟩
    refine ⟨?_, ht⟩
    by_contra! htL
    have hHigh := hL t htL.le
    change X t = level at hValue
    linarith only [hHigh, hValue]
  have hRightCompact : IsCompact rightSet := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter hClosed) (s := Icc 0 R) ?_
    rintro t ⟨ht, hValue⟩
    refine ⟨ht, ?_⟩
    by_contra! htR
    have hHigh := hR t htR.le
    change X t = level at hValue
    linarith only [hHigh, hValue]
  let L₀ := min L 0
  let R₀ := max R 0
  have hLval : level ≤ X L₀ := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hL L₀ (min_le_left _ _))
  have hRval : level ≤ X R₀ := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hR R₀ (le_max_left _ _))
  have h0 : X 0 ≤ level := hX0.trans_le hLevel
  obtain ⟨t, ht, htX⟩ := intermediate_value_Icc' (min_le_right L 0) X.continuous.continuousOn ⟨h0, hLval⟩
  obtain ⟨u, hu, huX⟩ := intermediate_value_Icc (le_max_right R 0) X.continuous.continuousOn ⟨h0, hRval⟩
  have hLeft : l ∈ leftSet := hLeftCompact.sInf_mem ⟨t, ht.2, htX⟩
  have hRight : r ∈ rightSet := hRightCompact.sSup_mem ⟨u, hu.1, huX⟩
  refine ⟨hLeft.1, hRight.1, hLeft.2, hRight.2, ?_⟩
  intro x hx
  by_contra! hLow
  rcases hx with hx | hx
  · let y := min L x
    have hY : level ≤ X y := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hL y (min_le_left _ _))
    obtain ⟨v, hv, hvX⟩ := intermediate_value_Icc' (min_le_right L x) X.continuous.continuousOn ⟨hLow, hY⟩
    have hvLeft : v ∈ leftSet := ⟨hv.2.trans (hx.le.trans hLeft.1), hvX⟩
    exact (not_le_of_gt (hv.2.trans_lt hx)) (csInf_le hLeftCompact.bddBelow hvLeft)
  · let y := max R x
    have hY : level ≤ X y := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (hR y (le_max_left _ _))
    obtain ⟨v, hv, hvX⟩ := intermediate_value_Icc (le_max_right R x) X.continuous.continuousOn ⟨hLow, hY⟩
    have hvRight : v ∈ rightSet := ⟨hRight.1.trans (hx.le.trans hv.1), hvX⟩
    exact (not_le_of_gt (hx.trans_le hv.1)) (le_csSup hRightCompact.bddAbove hvRight)

/-- Larger ancestor heights move the cut outwards on both plane tails. -/
theorem planeAncestorCut_nested (X : C(ℝ, ℝ)) (hX0 : X 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    planeAncestorLeft X y ≤ planeAncestorLeft X x ∧ planeAncestorRight X x ≤ planeAncestorRight X y := by
  obtain ⟨_, _, hxL, hxR, _⟩ := planeAncestorCut_spec X hX0 hBot hTop hx
  obtain ⟨_, _, _, _, hyTail⟩ := planeAncestorCut_spec X hX0 hBot hTop (hx.trans hxy)
  constructor
  · by_contra! hReversed
    have hBad := hyTail _ (Or.inl hReversed)
    rw [hxL] at hBad
    exact (not_lt_of_ge hxy) hBad
  · by_contra! hReversed
    have hBad := hyTail _ (Or.inr hReversed)
    rw [hxR] at hBad
    exact (not_lt_of_ge hxy) hBad

private theorem planeTreeSame_of_ancestor_tails (X : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (hX0 : X 0 = 0)
    {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r) (hHeight : X l = X r)
    (hHigh : ∀ u, u < l ∨ r < u → X l < X u) : planeTreeSame X l r := by
  have hlr := hl.trans hr
  have hMin : sInf (X '' planeLifetimeInterval l r) = X l := by
    by_cases hSign : 0 ≤ l * r
    · have hZero : l = 0 ∨ r = 0 := by
        by_contra! hn
        exact (not_le_of_gt (mul_neg_of_neg_of_pos (lt_of_le_of_ne hl hn.1) (lt_of_le_of_ne hr hn.2.symm))) hSign
      have hl0 : X l = 0 := by
        rcases hZero with h | h
        · simpa only [h] using hX0
        · exact hHeight.trans (by simpa only [h] using hX0)
      rw [planeLifetimeInterval, ite_eq_left hSign, uIcc_of_le hlr]
      have hNonempty : (X '' Icc l r).Nonempty := ⟨X l, l, ⟨le_rfl, hlr⟩, rfl⟩
      refine le_antisymm (csInf_le (isCompact_Icc.image X.continuous).bddBelow ?_) (le_csInf hNonempty ?_)
      · exact ⟨l, ⟨le_rfl, hlr⟩, rfl⟩
      · rintro _ ⟨u, _, rfl⟩
        rw [hl0]
        exact hX u
    · rw [planeLifetimeInterval, ite_eq_right hSign, min_eq_left hlr, max_eq_right hlr]
      have hNonempty : (X '' (Iic l ∪ Ici r)).Nonempty := ⟨X l, l, Or.inl self_mem_Iic, rfl⟩
      have hBound : ∀ u ∈ X '' (Iic l ∪ Ici r), X l ≤ u := by
        rintro _ ⟨u, hu | hu, rfl⟩
        · change u ≤ l at hu
          rcases lt_or_eq_of_le hu with hu | rfl
          · exact (hHigh u (Or.inl hu)).le
          · exact le_rfl
        · change r ≤ u at hu
          rcases lt_or_eq_of_le hu with hu | hEq
          · exact (hHigh u (Or.inr hu)).le
          · rw [← hEq, hHeight]
      exact le_antisymm (csInf_le ⟨X l, hBound⟩ ⟨l, Or.inl self_mem_Iic, rfl⟩)
        (le_csInf hNonempty hBound)
  change X l + X r - 2 * sInf (X '' planeLifetimeInterval l r) = 0
  rw [hMin, ← hHeight]
  ring

/-- Both conclusions of the plane half of CLG Lemma 5 on the actual
last-exit windows, from the first two low-label tests in (9). -/
theorem planeCLG_localization_of_ancestor_label_bounds (T : ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (X Z : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (hX0 : X 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop) (hzRoot : Z 0 = 0)
    (hTree : ∀ s t, planeTreeSame X s t → Z s = Z t) (radius : ℝ≥0) (hr : 0 < radius)
    (hLow₁ : ∃ x ∈ Icc 0 A, Z (planeAncestorRight X x) ≤ -10 * (radius : ℝ))
    (hLow₂ : ∃ x ∈ Icc A B, Z (planeAncestorRight X x) ≤ -10 * (radius : ℝ)) :
    let a := planeAncestorRight X A
    let b := T + planeAncestorLeft X A
    let c := planeAncestorRight X B
    let d := T + planeAncestorLeft X B
    let q := planeCodeProjection X Z
    0 ≤ a ∧ a ≤ c ∧ b ≤ T ∧ d ≤ b ∧
      (∀ t, q t ∈ closedBall (q 0) radius → t ∈ planeEndWindows T a b) ∧
      ∀ s t : planeEndWindows T c d, (s : ℝ) ∈ planeEndWindows T a b → (t : ℝ) ∈ planeEndWindows T a b →
        q s ∈ closedBall (q 0) radius → q t ∈ closedBall (q 0) radius →
        dist (q s) (q t) = (planeWindowChainEDistance T c d X Z s t).toReal := by
  intro a b c d q
  obtain ⟨hLeftA, ha, _, _, _⟩ := planeAncestorCut_spec X hX0 hBot hTop hA
  obtain ⟨hLeftB, hc, _, _, _⟩ := planeAncestorCut_spec X hX0 hBot hTop (hA.trans hAB)
  obtain ⟨hDB, hac⟩ := planeAncestorCut_nested X hX0 hBot hTop hA hAB
  have hb : b ≤ T := by dsimp [b]; linarith only [hLeftA]
  have hd : d ≤ T := by dsimp [d]; linarith only [hLeftB]
  refine ⟨ha, hac, hb, add_le_add le_rfl hDB, ?_, ?_⟩
  · obtain ⟨x, hx, hz⟩ := hLow₁
    obtain ⟨hl, hu, hHeightL, hHeightR, hTail⟩ := planeAncestorCut_spec X hX0 hBot hTop hx.1
    obtain ⟨hlab, hRightSmall⟩ := planeAncestorCut_nested X hX0 hBot hTop hx.1 hx.2
    have hTail' (t : ℝ) (ht : t < planeAncestorLeft X x ∨ planeAncestorRight X x < t) :
        X (planeAncestorLeft X x) < X t := by rw [hHeightL]; exact hTail t ht
    have hSame := hTree _ _ (planeTreeSame_of_ancestor_tails X hX hX0 hl hu (hHeightL.trans hHeightR.symm) hTail')
    have hl' : b - T ≤ planeAncestorLeft X x := by dsimp [b]; linarith only [hlab]
    have hr' : (0 : ℝ) < radius := by exact_mod_cast hr
    have hLow : (radius : ℝ) < Z 0 - Z (planeAncestorLeft X x) := by linarith only [hzRoot, hSame, hz, hr']
    exact planeBallPreimages_in_endWindows_of_low_cut ha hb X Z hX hl hu hl' hRightSmall
      (hHeightL.trans hHeightR.symm) hTail' hSame hTree radius hLow
  · intro s t hs _ hsBall htBall
    obtain ⟨x, hx, hz⟩ := hLow₂
    obtain ⟨hl, hu, hHeightL, hHeightR, hTail⟩ := planeAncestorCut_spec X hX0 hBot hTop (hA.trans hx.1)
    obtain ⟨hLeftSmall, hRightSmall⟩ := planeAncestorCut_nested X hX0 hBot hTop hA hx.1
    obtain ⟨hLeftLarge, hRightLarge⟩ := planeAncestorCut_nested X hX0 hBot hTop (hA.trans hx.1) hx.2
    have hdl : d - T ≤ planeAncestorLeft X x := by dsimp [d]; linarith only [hLeftLarge]
    have hlb : planeAncestorLeft X x ≤ b - T := by dsimp [b]; linarith only [hLeftSmall]
    have hTail' (t : ℝ) (ht : t < planeAncestorLeft X x ∨ planeAncestorRight X x < t) :
        X (planeAncestorLeft X x) < X t := by rw [hHeightL]; exact hTail t ht
    have hSame := hTree _ _ (planeTreeSame_of_ancestor_tails X hX hX0 hl hu (hHeightL.trans hHeightR.symm) hTail')
    exact planeWindowChain_dist_eq_of_low_cut ha hb hc hd X Z hX hzRoot hTree radius hr hl hu hdl hlb
      hRightSmall hRightLarge (hHeightL.trans hHeightR.symm) hTail' hSame (hSame.trans_le hz) s t hs hsBall htBall

end WP.V5.Brownian.TangentCoding
