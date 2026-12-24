import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteAncestorCuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneAncestorCuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.LocalizedSourceCoupling

/-! The finite and plane cutoffs agree on the same original matched
lifetime windows. The low ancestor labels give both parts of Lemma 5. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open Set Filter
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

/-- All the original finite last and first visit times coincide with the
plane last-exit times under the common time translations. -/
theorem clgAncestorTimes_match {T a b H : ℝ} (hT : 0 < T) (_ha : 0 ≤ a) (hab : a < b) (_hb : b ≤ T)
    (haMid : a ≤ T / 2) (hMidb : T / 2 ≤ b)
    (e X : C(ℝ, ℝ)) (he0 : e 0 = 0) (heT : e T = 0) (hX0 : X 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop)
    (hLife : ∀ t ∈ finiteEndWindows T a b, e t = X (tangentTime T a t))
    (hMiddle : ∀ t ∈ Icc a b, H < e t) (hTail : ∀ t, t ≤ b - T ∨ a ≤ t → H < X t)
    {level : ℝ} (hLevel : 0 ≤ level) (hLevelH : level ≤ H) :
    finiteAncestorLeft T e level ∈ Icc 0 a ∧ finiteAncestorRight T e level ∈ Icc b T ∧
      finiteAncestorLeft T e level = planeAncestorRight X level ∧
      finiteAncestorRight T e level = T + planeAncestorLeft X level := by
  have hMid := hLevelH.trans_lt (hMiddle (T / 2) ⟨haMid, hMidb⟩)
  obtain ⟨hLeft, hRight, hEL, hER, _, _, _⟩ := finiteAncestorCut_spec T hT e he0 heT hLevel hMid
  obtain ⟨hXL, _, hXLval, _, _⟩ := planeAncestorCut_spec X hX0 hBot hTop hLevel
  have hLeftBound {t : ℝ} (ht : t ∈ Icc 0 (T / 2)) (htE : e t = level) : t ≤ a := by
    by_contra! h
    exact (not_lt_of_ge hLevelH) (htE ▸ hMiddle t ⟨h.le, ht.2.trans hMidb⟩)
  have hRightBound {t : ℝ} (ht : t ∈ Icc (T / 2) T) (htE : e t = level) : b ≤ t := by
    by_contra! h
    exact (not_lt_of_ge hLevelH) (htE ▸ hMiddle t ⟨haMid.trans ht.1, h.le⟩)
  have hPlaneLeft {t : ℝ} (htX : X t = level) : b - T ≤ t := by
    by_contra! h
    exact (not_lt_of_ge hLevelH) (htX ▸ hTail t (Or.inl h.le))
  have hLeftWin : finiteAncestorLeft T e level ∈ Icc 0 a := ⟨hLeft.1, hLeftBound hLeft hEL⟩
  have hRightWin : finiteAncestorRight T e level ∈ Icc b T := ⟨hRightBound hRight hER, hRight.2⟩
  refine ⟨hLeftWin, hRightWin, ?_, ?_⟩
  · have hSets : Icc 0 (T / 2) ∩ e ⁻¹' {level} = Ici 0 ∩ X ⁻¹' {level} := by
      ext t
      constructor
      · rintro ⟨ht, htE⟩
        have htWin : t ∈ Icc 0 a := ⟨ht.1, hLeftBound ht htE⟩
        have hVal := hLife t (Or.inl htWin)
        rw [tangentTime_of_first htWin] at hVal
        exact ⟨ht.1, hVal.symm.trans htE⟩
      · rintro ⟨ht, htX⟩
        have htA : t ≤ a := by
          by_contra! h
          exact (not_lt_of_ge hLevelH) (htX ▸ hTail t (Or.inr h.le))
        have hVal := hLife t (Or.inl ⟨ht, htA⟩)
        rw [tangentTime_of_first ⟨ht, htA⟩] at hVal
        exact ⟨⟨ht, htA.trans haMid⟩, hVal.trans htX⟩
    rw [finiteAncestorLeft, planeAncestorRight, hSets]
  · let left := planeAncestorLeft X level
    let right := finiteAncestorRight T e level
    have hPlaneFin : T + left ∈ Icc b T := by
      have hB := hPlaneLeft hXLval
      change b ≤ T + left ∧ T + left ≤ T
      change b - T ≤ left at hB
      change left ≤ 0 at hXL
      constructor <;> linarith only [hB, hXL]
    have hValFin := hLife (T + left) (Or.inr hPlaneFin)
    rw [tangentTime_of_last hab hPlaneFin, add_sub_cancel_left] at hValFin
    have hValPlane := hLife right (Or.inr hRightWin)
    rw [tangentTime_of_last hab hRightWin] at hValPlane
    have hFinSet : BddBelow (Icc (T / 2) T ∩ e ⁻¹' ({level} : Set ℝ)) := by
      exact ⟨T / 2, fun _ ht => ht.1.1⟩
    have hPlaneSet : BddBelow (Iic 0 ∩ X ⁻¹' ({level} : Set ℝ)) :=
      ⟨b - T, fun _ ht => hPlaneLeft ht.2⟩
    apply le_antisymm
    · exact csInf_le hFinSet ⟨⟨hMidb.trans hPlaneFin.1, hPlaneFin.2⟩, hValFin.trans hXLval⟩
    · have hPlane : left ≤ right - T := csInf_le hPlaneSet ⟨sub_nonpos.mpr hRightWin.2, hValPlane.symm.trans hER⟩
      linarith only [hPlane]

/-- The original midpoint and two-sided height bounds, common lifetime
and label windows, and the low labels of (9) imply `CLGChainLocalization`
on the same four actual ancestor times. -/
theorem clgChainLocalization_of_matched_ancestor_event {T a b A B H : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (haMid : a ≤ T / 2) (hMidb : T / 2 ≤ b)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hBH : B ≤ H)
    (e z X Z : C(ℝ, ℝ)) (he0 : e 0 = 0) (heT : e T = 0) (hz0 : z 0 = 0)
    (hX : ∀ t, 0 ≤ X t) (hX0 : X 0 = 0) (hZ0 : Z 0 = 0)
    (hBot : Tendsto X atBot atTop) (hTop : Tendsto X atTop atTop)
    (hFiniteTree : ∀ s t, finiteTreeSame T e s t → z s = z t)
    (hPlaneTree : ∀ s t, planeTreeSame X s t → Z s = Z t)
    (hLife : ∀ t ∈ finiteEndWindows T a b, e t = X (tangentTime T a t))
    (hMiddle : sInf (e '' Icc a b) = sInf (X '' (Iic (b - T) ∪ Ici a)))
    (hHigh : H < sInf (X '' (Iic (b - T) ∪ Ici a)))
    (hLabel : ∀ t ∈ finiteEndWindows T a b, z t = Z (tangentTime T a t))
    (r : ℝ≥0) (hr : 0 < r)
    (hLow₁ : ∃ x ∈ Icc 0 A, Z (planeAncestorRight X x) ≤ -10 * (r : ℝ))
    (hLow₂ : ∃ x ∈ Icc A B, Z (planeAncestorRight X x) ≤ -10 * (r : ℝ))
    (hLow₃ : ∃ x ∈ Icc B H, Z (planeAncestorRight X x) ≤ -10 * (r : ℝ)) :
    CLGChainLocalization T hT.le r a b e z X Z := by
  have hTail (t : ℝ) (ht : t ≤ b - T ∨ a ≤ t) : H < X t :=
    hHigh.trans_le (csInf_le ⟨0, by rintro _ ⟨u, _, rfl⟩; exact hX u⟩ ⟨t, ht, rfl⟩)
  have hAbove (t : ℝ) (ht : t ∈ Icc a b) : H < e t := by
    rw [← hMiddle] at hHigh
    exact hHigh.trans_le (csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨t, ht, rfl⟩)
  have hMatch (level : ℝ) (h0 : 0 ≤ level) (hH : level ≤ H) :=
    clgAncestorTimes_match hT ha hab hb haMid hMidb e X he0 heT hX0 hBot hTop hLife hAbove hTail h0 hH
  have hZ (level : ℝ) (h0 : 0 ≤ level) (hH : level ≤ H) :
      z (finiteAncestorLeft T e level) = Z (planeAncestorRight X level) := by
    obtain ⟨hTime, _, hEq, _⟩ := hMatch level h0 hH
    have hValue := hLabel _ (Or.inl hTime)
    rw [tangentTime_of_first hTime] at hValue
    exact hValue.trans (congrArg Z hEq)
  have hFinite₁ : ∃ x ∈ Icc 0 A, z (finiteAncestorLeft T e x) ≤ -10 * (r : ℝ) := by
    obtain ⟨x, hx, hLow⟩ := hLow₁
    exact ⟨x, hx, (hZ x hx.1 (hx.2.trans (hAB.trans hBH))).trans_le hLow⟩
  have hFinite₂ : ∃ x ∈ Icc A B, z (finiteAncestorLeft T e x) ≤ -10 * (r : ℝ) := by
    obtain ⟨x, hx, hLow⟩ := hLow₂
    exact ⟨x, hx, (hZ x (hA.trans hx.1) (hx.2.trans hBH)).trans_le hLow⟩
  have hFinite₃ : ∃ x ∈ Icc B H, z (finiteAncestorLeft T e x) ≤ -10 * (r : ℝ) := by
    obtain ⟨x, hx, hLow⟩ := hLow₃
    exact ⟨x, hx, (hZ x (hA.trans (hAB.trans hx.1)) hx.2).trans_le hLow⟩
  obtain ⟨hA0, hAC, _, hDB, hBT, hFS, hFC⟩ := finiteCLG_localization_of_ancestor_label_bounds hT hA hAB hBH
    e z he0 heT (hAbove (T / 2) ⟨haMid, hMidb⟩) hz0 hFiniteTree r hr hFinite₁ hFinite₂ hFinite₃
  obtain ⟨_, _, hAMatch, hBMatch⟩ := hMatch A hA (hAB.trans hBH)
  obtain ⟨hCWin, hDWin, hCMatch, hDMatch⟩ := hMatch B (hA.trans hAB) hBH
  have hP := planeCLG_localization_of_ancestor_label_bounds T hA hAB X Z hX hX0 hBot hTop hZ0 hPlaneTree r hr hLow₁ hLow₂
  dsimp only at hP
  rw [← hAMatch, ← hBMatch, ← hCMatch, ← hDMatch] at hP
  obtain ⟨_, _, _, _, hPS, hPC⟩ := hP
  exact ⟨finiteAncestorLeft T e A, finiteAncestorRight T e A,
    finiteAncestorLeft T e B, finiteAncestorRight T e B,
    hA0, hAC, hCWin.2, hDWin.1, hDB, hBT, hFS, hPS, hFC, hPC⟩

end WP.V5.Brownian.TangentCoding
