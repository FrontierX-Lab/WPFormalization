import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowMetricBound

/-! Curien–Le Gall's Lemma 6 on the original codes. Both formulas from
Lemma 5 are used only where their own ball membership is already known. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Metric
open scoped NNReal ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The original finite and plane ball-membership and distance equalities
follow from their separate chain localization identities, using the same
matching lifetime and label paths. -/
theorem measured_tangent_window_match_of_localized_chains
    {T a b c d A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ T)
    (hc : c ≤ A) (hd : B ≤ d) (hc0 : 0 ≤ c) (hdT : d ≤ T)
    (ha : a ≤ c) (hb : d ≤ b) (ha0 : 0 ≤ a)
    (r : ℝ≥0) (e z X Z : ℝ → ℝ)
    (he : ∀ u ∈ Icc 0 T, 0 ≤ e u) (hX : ∀ u, 0 ≤ X u) (hX0 : X 0 = 0)
    (hLife : ∀ u ∈ finiteEndWindows T A B, e u = X (tangentTime T A u))
    (hMiddle : sInf (e '' Icc A B) = sInf (X '' (Iic (B-T) ∪ Ici A)))
    (hLabel : ∀ u ∈ finiteEndWindows T A B, z u = Z (tangentTime T A u)) :
    let hT := hc0.trans (hc.trans (hAB.le.trans hB))
    let p := realFiniteCodeProjection T hT e z
    let q := planeCodeProjection X Z
    (∀ s t : finiteEndWindows T c d, (s:ℝ) ∈ finiteEndWindows T a b →
      (t:ℝ) ∈ finiteEndWindows T a b → p s ∈ closedBall (p 0) (r:ℝ) →
      p t ∈ closedBall (p 0) (r:ℝ) →
        dist (p s) (p t) = (finiteWindowChainEDistance T c d e z s t).toReal) →
    (∀ s t : planeEndWindows T c d, (s:ℝ) ∈ planeEndWindows T a b →
      (t:ℝ) ∈ planeEndWindows T a b → q s ∈ closedBall (q 0) (r:ℝ) →
      q t ∈ closedBall (q 0) (r:ℝ) →
        dist (q s) (q t) = (planeWindowChainEDistance T c d X Z s t).toReal) →
    (∀ t ∈ finiteEndWindows T a b, p t ∈ closedBall (p 0) (r:ℝ) ↔
      q (tangentTime T a t) ∈ closedBall (q 0) (r:ℝ)) ∧
    (∀ s ∈ finiteEndWindows T a b, ∀ t ∈ finiteEndWindows T a b,
      p s ∈ closedBall (p 0) (r:ℝ) → p t ∈ closedBall (p 0) (r:ℝ) →
        dist (p s) (p t) = dist (q (tangentTime T a s)) (q (tangentTime T a t))) := by
  intro hT p q hFinite hPlane
  have hcd := hc.trans_lt (hAB.trans_le hd)
  have hab := ha.trans_lt (hcd.trans_le hb)
  let f := planeWindowTime (T := T) hcd
  have hSub := finiteEndWindows_mono (T := T) ha hb
  have h0 : (0 : ℝ) ∈ finiteEndWindows T a b := Or.inl ⟨le_rfl,ha0⟩
  let rt : finiteEndWindows T c d := ⟨0,hSub h0⟩
  have hRoot : (f rt : ℝ) = 0 := tangentTime_of_first (T := T) ⟨le_rfl,hc0⟩
  have hMap {t : ℝ} (ht : t ∈ finiteEndWindows T a b) :
      (f ⟨t,hSub ht⟩ : ℝ) = tangentTime T a t :=
    (tangentTime_eq_of_nested_endWindows hcd ha hb ht).symm
  have hSmall (u : finiteEndWindows T c d) (hu : (u:ℝ) ∈ finiteEndWindows T a b) :
      (f u : ℝ) ∈ planeEndWindows T a b := by
    rw [← image_tangentTime_endWindows hab]
    exact ⟨u,hu,(hMap hu).symm⟩
  have hChains (u v : finiteEndWindows T c d) :
      finiteWindowChainEDistance T c d e z u v = planeWindowChainEDistance T c d X Z (f u) (f v) :=
    windowChainEDistance_match_from_source hA hAB hB hc hd e z X Z he hX hX0 hLife hMiddle hLabel u v
  have hMem (t : ℝ) (ht : t ∈ finiteEndWindows T a b) :
      p t ∈ closedBall (p 0) (r:ℝ) ↔ q (tangentTime T a t) ∈ closedBall (q 0) (r:ℝ) := by
    let u : finiteEndWindows T c d := ⟨t,hSub ht⟩
    have hF : p rt ∈ closedBall (p 0) (r:ℝ) := mem_closedBall_self r.property
    have hP : q (f rt) ∈ closedBall (q 0) (r:ℝ) := by rw [hRoot]; exact mem_closedBall_self r.property
    rw [← hMap ht]
    change p u ∈ closedBall (p rt) (r:ℝ) ↔ q (f u) ∈ closedBall (q 0) (r:ℝ)
    constructor
    · intro hu
      have hLocal := hFinite u rt ht h0 hu hF
      have hBW := planeCode_dist_le_windowChain T c d X Z (f u) (f rt)
      change dist (q (f u)) (q (f rt)) ≤ _ at hBW
      rw [hRoot,← hChains,← hLocal] at hBW
      exact hBW.trans hu
    · intro hu
      have hLocal := hPlane (f u) (f rt) (hSmall u ht) (hSmall rt h0) hu hP
      have hBW := finiteCode_dist_le_windowChain hc0 hcd hdT hT e z u rt
      change dist (p u) (p rt) ≤ _ at hBW
      rw [hChains,← hLocal,hRoot] at hBW
      exact hBW.trans hu
  refine ⟨hMem,?_⟩
  intro s hs t ht hsF htF
  let u : finiteEndWindows T c d := ⟨s,hSub hs⟩
  let v : finiteEndWindows T c d := ⟨t,hSub ht⟩
  have hu : q (f u) ∈ closedBall (q 0) (r:ℝ) := by
    rw [hMap hs]
    exact (hMem s hs).mp hsF
  have hv : q (f v) ∈ closedBall (q 0) (r:ℝ) := by
    rw [hMap ht]
    exact (hMem t ht).mp htF
  have hEq := (hFinite u v hs ht hsF htF).trans
    ((congrArg ENNReal.toReal (hChains u v)).trans
      (hPlane (f u) (f v) (hSmall u hs) (hSmall v ht) hu hv).symm)
  rw [← hMap hs,← hMap ht]
  exact hEq

end WP.V5.Brownian.TangentCoding
