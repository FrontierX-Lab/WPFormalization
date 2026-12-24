import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteWindowChainRestriction

/-! The finite-side stopping windows in Curien–Le Gall, Lemma 5, are
constructed from the last and first contour visits around the midpoint. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Metric
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The last visit to a lifetime level before the midpoint. -/
def finiteAncestorLeft (T : ℝ) (e : C(ℝ, ℝ)) (level : ℝ) : ℝ :=
  sSup (Icc 0 (T / 2) ∩ e ⁻¹' {level})

/-- The first visit to a lifetime level after the midpoint. -/
def finiteAncestorRight (T : ℝ) (e : C(ℝ, ℝ)) (level : ℝ) : ℝ :=
  sInf (Icc (T / 2) T ∩ e ⁻¹' {level})

/-- Actual cut times for a finite excursion whose midpoint is above the
specified level. The entire intervening open interval has greater lifetime. -/
theorem finiteAncestorCut_spec (T : ℝ) (hT : 0 < T) (e : C(ℝ, ℝ))
    (hStart : e 0 = 0) (hEnd : e T = 0) {level : ℝ} (hLevel : 0 ≤ level) (hMid : level < e (T / 2)) :
    let l := finiteAncestorLeft T e level
    let r := finiteAncestorRight T e level
    l ∈ Icc 0 (T / 2) ∧ r ∈ Icc (T / 2) T ∧ e l = level ∧ e r = level ∧
      l < T / 2 ∧ T / 2 < r ∧ ∀ u ∈ Ioo l r, level < e u := by
  intro l r
  let leftSet := Icc 0 (T / 2) ∩ e ⁻¹' {level}
  let rightSet := Icc (T / 2) T ∩ e ⁻¹' {level}
  have hClosed : IsClosed (e ⁻¹' ({level} : Set ℝ)) := isClosed_singleton.preimage e.continuous
  have hlCompact : IsCompact leftSet := isCompact_Icc.inter_right hClosed
  have hrCompact : IsCompact rightSet := isCompact_Icc.inter_right hClosed
  have hLeftValue : level ∈ Icc (e 0) (e (T / 2)) := by rw [hStart]; exact ⟨hLevel, hMid.le⟩
  have hRightValue : level ∈ Icc (e T) (e (T / 2)) := by rw [hEnd]; exact ⟨hLevel, hMid.le⟩
  obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc (by positivity : 0 ≤ T / 2) e.continuous.continuousOn hLeftValue
  obtain ⟨y, hy, hyE⟩ := intermediate_value_Icc' (by linarith : T / 2 ≤ T) e.continuous.continuousOn hRightValue
  have hl : l ∈ leftSet := hlCompact.sSup_mem ⟨x, hx, hxE⟩
  have hr : r ∈ rightSet := hrCompact.sInf_mem ⟨y, hy, hyE⟩
  have hleft : e l = level := hl.2
  have hright : e r = level := hr.2
  have hlMid : l < T / 2 := lt_of_le_of_ne hl.1.2 fun h => (ne_of_gt hMid) (h ▸ hleft)
  have hrMid : T / 2 < r := lt_of_le_of_ne hr.1.1 fun h => (ne_of_gt hMid) (h.symm ▸ hright)
  refine ⟨hl.1, hr.1, hleft, hright, hlMid, hrMid, ?_⟩
  intro u hu
  by_contra! hLow
  rcases le_total u (T / 2) with huMid | huMid
  · obtain ⟨v, hv, hvE⟩ := intermediate_value_Icc huMid e.continuous.continuousOn
      (show level ∈ Icc (e u) (e (T / 2)) from ⟨hLow, hMid.le⟩)
    have hvLeft : v ∈ leftSet := ⟨⟨hl.1.1.trans (hu.1.le.trans hv.1), hv.2⟩, hvE⟩
    exact (not_le_of_gt (hu.1.trans_le hv.1)) (le_csSup hlCompact.bddAbove hvLeft)
  · obtain ⟨v, hv, hvE⟩ := intermediate_value_Icc' huMid e.continuous.continuousOn
      (show level ∈ Icc (e u) (e (T / 2)) from ⟨hLow, hMid.le⟩)
    have hvRight : v ∈ rightSet := ⟨⟨hv.1, hv.2.trans (hu.2.le.trans hr.1.2)⟩, hvE⟩
    exact (not_le_of_gt (hv.2.trans_lt hu.2)) (csInf_le hrCompact.bddBelow hvRight)

/-- The actual left and right ancestor times nest when the lifetime level increases. -/
theorem finiteAncestorCut_nested (T : ℝ) (hT : 0 < T) (e : C(ℝ, ℝ))
    (hStart : e 0 = 0) (hEnd : e T = 0) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < e (T / 2)) :
    finiteAncestorLeft T e x ≤ finiteAncestorLeft T e y ∧ finiteAncestorRight T e y ≤ finiteAncestorRight T e x := by
  obtain ⟨_, _, hxL, hxR, hxMid, hxMid', _⟩ := finiteAncestorCut_spec T hT e hStart hEnd hx (hxy.trans_lt hy)
  obtain ⟨_, _, _, _, hyMid, hyMid', hyAbove⟩ := finiteAncestorCut_spec T hT e hStart hEnd (hx.trans hxy) hy
  constructor
  · by_contra! hReversed
    have hBad := hyAbove _ ⟨hReversed, hxMid.trans hyMid'⟩
    rw [hxL] at hBad
    exact (not_lt_of_ge hxy) hBad
  · by_contra! hReversed
    have hBad := hyAbove _ ⟨hyMid.trans hxMid', hReversed⟩
    rw [hxR] at hBad
    exact (not_lt_of_ge hxy) hBad

private theorem finiteTreeSame_of_ancestor_interval {T : ℝ} (e : C(ℝ, ℝ)) (l r : Icc 0 T)
    (hlr : (l : ℝ) ≤ r) (hHeight : e l = e r) (hAbove : ∀ u ∈ Ioo (l : ℝ) r, e l < e u) :
    finiteTreeSame T e l r := by
  have hInf : sInf (e '' Icc (l : ℝ) (r : ℝ)) = e l := by
    apply le_antisymm (csInf_le (isCompact_Icc.image e.continuous).bddBelow ⟨l, ⟨le_rfl, hlr⟩, rfl⟩)
    refine le_csInf ⟨e l, ⟨l, ⟨le_rfl, hlr⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases lt_or_eq_of_le hu.1 with hlu | hlu
    · rcases lt_or_eq_of_le hu.2 with hur | hur
      · exact (hAbove u ⟨hlu, hur⟩).le
      · rw [hur, hHeight]
    · rw [← hlu]
  change e l + e r - 2 * sInf (e '' uIcc (l : ℝ) (r : ℝ)) = 0
  rw [uIcc_of_le hlr, hInf, ← hHeight]
  ring

/-- The finite-side conclusions of CLG Lemma 5 on its original nested
stopping windows, from the three low-label intervals in (9). -/
theorem finiteCLG_localization_of_ancestor_label_bounds {T A B C : ℝ} (hT : 0 < T)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hBC : B ≤ C) (e z : C(ℝ, ℝ))
    (hStart : e 0 = 0) (hEnd : e T = 0) (hMid : C < e (T / 2)) (hzRoot : z 0 = 0)
    (hTreeLabels : ∀ x y, finiteTreeSame T e x y → z x = z y)
    (radius : ℝ≥0) (hRadius : 0 < radius)
    (hLow₁ : ∃ x ∈ Icc 0 A, z (finiteAncestorLeft T e x) ≤ -10 * (radius : ℝ))
    (hLow₂ : ∃ x ∈ Icc A B, z (finiteAncestorLeft T e x) ≤ -10 * (radius : ℝ))
    (hLow₃ : ∃ x ∈ Icc B C, z (finiteAncestorLeft T e x) ≤ -10 * (radius : ℝ)) :
    let a := finiteAncestorLeft T e A
    let b := finiteAncestorRight T e A
    let c := finiteAncestorLeft T e B
    let d := finiteAncestorRight T e B
    let p := realFiniteCodeProjection T hT.le e z
    0 ≤ a ∧ a ≤ c ∧ c < d ∧ d ≤ b ∧ b ≤ T ∧
      (∀ t ∈ Icc 0 T, p t ∈ closedBall (p 0) radius → t ∈ finiteEndWindows T a b) ∧
      ∀ s t : finiteEndWindows T c d, (s : ℝ) ∈ finiteEndWindows T a b → (t : ℝ) ∈ finiteEndWindows T a b →
        p s ∈ closedBall (p 0) radius → p t ∈ closedBall (p 0) radius →
        dist (p s) (p t) = (finiteWindowChainEDistance T c d e z s t).toReal := by
  intro a b c d p
  have hBmid := hBC.trans_lt hMid
  have hAmid := hAB.trans_lt hBmid
  obtain ⟨ha, hb, _, _, _, _, _⟩ := finiteAncestorCut_spec T hT e hStart hEnd hA hAmid
  obtain ⟨hc, hd, _, _, hcMid, hdMid, _⟩ := finiteAncestorCut_spec T hT e hStart hEnd (hA.trans hAB) hBmid
  have hMidT : T / 2 ≤ T := by linarith
  have hMid0 : 0 ≤ T / 2 := by positivity
  obtain ⟨hac, hdb⟩ := finiteAncestorCut_nested T hT e hStart hEnd hA hAB hBmid
  refine ⟨ha.1, hac, hcMid.trans hdMid, hdb, hb.2, ?_, ?_⟩
  · obtain ⟨x, hx, hLow⟩ := hLow₁
    obtain ⟨hL, hR, heL, heR, hLM, hRM, hAbove⟩ :=
      finiteAncestorCut_spec T hT e hStart hEnd hx.1 (hx.2.trans_lt hAmid)
    obtain ⟨hl, hr⟩ := finiteAncestorCut_nested T hT e hStart hEnd hx.1 hx.2 hAmid
    let l : Icc (0 : ℝ) T := ⟨finiteAncestorLeft T e x, hL.1, hL.2.trans hMidT⟩
    let r : Icc (0 : ℝ) T := ⟨finiteAncestorRight T e x, hMid0.trans hR.1, hR.2⟩
    have hHeight : e l = e r := heL.trans heR.symm
    have hHigh : ∀ u ∈ Ioo (l : ℝ) r, e l < e u := by
      intro u hu
      change e (finiteAncestorLeft T e x) < e u
      rw [heL]
      exact hAbove u hu
    have hz := hTreeLabels l r (finiteTreeSame_of_ancestor_interval e l r (hLM.le.trans hRM.le) hHeight hHigh)
    have hRadius' : (0 : ℝ) < radius := by exact_mod_cast hRadius
    have hCut : (radius : ℝ) < z 0 - z l := by
      change (radius : ℝ) < z 0 - z (finiteAncestorLeft T e x)
      linarith only [hLow, hzRoot, hRadius']
    exact finiteBallPreimages_in_endWindows_of_low_cut hT.le e z l r hl hr hHeight hHigh hz hTreeLabels radius hCut
  · intro s t hs _ hsBall htBall
    obtain ⟨x, hx, hzLow⟩ := hLow₂
    have hx0 := hA.trans hx.1
    obtain ⟨hL, hR, heL, heR, hLM, hRM, hAbove⟩ :=
      finiteAncestorCut_spec T hT e hStart hEnd hx0 (hx.2.trans_lt hBmid)
    obtain ⟨hal, hrb⟩ := finiteAncestorCut_nested T hT e hStart hEnd hA hx.1 (hx.2.trans_lt hBmid)
    obtain ⟨hlc, hdr⟩ := finiteAncestorCut_nested T hT e hStart hEnd hx0 hx.2 hBmid
    let l : Icc (0 : ℝ) T := ⟨finiteAncestorLeft T e x, hL.1, hL.2.trans hMidT⟩
    let r : Icc (0 : ℝ) T := ⟨finiteAncestorRight T e x, hMid0.trans hR.1, hR.2⟩
    have hHeight : e l = e r := heL.trans heR.symm
    have hHigh : ∀ u ∈ Ioo (l : ℝ) r, e l < e u := by
      intro u hu
      change e (finiteAncestorLeft T e x) < e u
      rw [heL]
      exact hAbove u hu
    have hSame := hTreeLabels l r (finiteTreeSame_of_ancestor_interval e l r (hLM.le.trans hRM.le) hHeight hHigh)
    have hDeep : ∃ u ∈ Icc c d, z u ≤ -10 * (radius : ℝ) := by
      obtain ⟨y, hy, hz⟩ := hLow₃
      have hyMid := hy.2.trans_lt hMid
      obtain ⟨_, _, _, _, hyL, _, _⟩ := finiteAncestorCut_spec T hT e hStart hEnd ((hA.trans hAB).trans hy.1) hyMid
      have hcy := (finiteAncestorCut_nested T hT e hStart hEnd (hA.trans hAB) hy.1 hyMid).1
      exact ⟨finiteAncestorLeft T e y, ⟨hcy, hyL.le.trans hdMid.le⟩, hz⟩
    exact finiteWindowChain_dist_eq_of_low_cuts hT.le hc.1 (hcMid.trans hdMid) hd.2 e z hzRoot hTreeLabels
      radius hRadius l r hal hlc hdr hrb hHeight hHigh hSame hzLow hDeep s t hs hsBall htBall

end WP.V5.Brownian.TangentCoding
