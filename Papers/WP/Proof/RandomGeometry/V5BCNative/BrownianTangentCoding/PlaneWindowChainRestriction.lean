import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneLabelBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ShortContourChains
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowMetricBound

/-! Plane-side support and chain restriction in Curien–Le Gall, Lemma 5(ii),
on the same two-sided time windows used in the measured tangent transport. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private theorem planeEndWindows_eq_interval {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) :
    planeEndWindows T a b = Icc (b - T) a := by
  rw [planeEndWindows, union_comm, Icc_union_Icc_eq_Icc (sub_nonpos.mpr hb) ha]

/-- Plane-ball preimages lie in the original small window in the presence
of its low-labeled common ancestor cut. -/
theorem planeBallPreimages_in_endWindows_of_low_cut {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (X Z : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u)
    (hlab : b - T ≤ l) (huab : u ≤ a) (hHeight : X l = X u)
    (hHigh : ∀ t, t < l ∨ u < t → X l < X t)
    (hCommon : Z l = Z u) (hTree : ∀ s t, planeTreeSame X s t → Z s = Z t)
    (r : ℝ≥0) (hLow : (r : ℝ) < Z 0 - Z l) :
    ∀ t, planeCodeProjection X Z t ∈ closedBall (planeCodeProjection X Z 0) r → t ∈ planeEndWindows T a b := by
  intro t ht
  rw [planeEndWindows_eq_interval ha hb]
  by_contra hOut
  have hOut' : t ∉ Icc l u := fun h => hOut ⟨hlab.trans h.1, h.2.trans huab⟩
  have hBound := planeCode_dist_lower_of_low_cut X Z hX hl hu hHeight hHigh hCommon hTree 0 t ⟨hl, hu⟩ hOut'
  have htDist : dist (planeCodeProjection X Z 0) (planeCodeProjection X Z t) ≤ r := by
    simpa only [dist_comm] using mem_closedBall.mp ht
  exact (not_le_of_gt hLow) (hBound.trans htDist)

/-- The original large plane time window gives the exact chain formula
(11) on the smaller root ball in the presence of the middle low cut. -/
theorem planeWindowChain_dist_eq_of_low_cut {T a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hc : 0 ≤ c) (hd : d ≤ T)
    (X Z : C(ℝ, ℝ)) (hX : ∀ t, 0 ≤ X t) (hzRoot : Z 0 = 0)
    (hTree : ∀ s t, planeTreeSame X s t → Z s = Z t)
    (r : ℝ≥0) (hr : 0 < r) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u)
    (hdl : d - T ≤ l) (hlb : l ≤ b - T) (hau : a ≤ u) (huc : u ≤ c)
    (hHeight : X l = X u) (hHigh : ∀ t, t < l ∨ u < t → X l < X t)
    (hCommon : Z l = Z u) (hLow : Z l ≤ -10 * (r : ℝ))
    (s t : planeEndWindows T c d) (hs : (s : ℝ) ∈ planeEndWindows T a b)
    (hsBall : planeCodeProjection X Z s ∈ closedBall (planeCodeProjection X Z 0) r)
    (htBall : planeCodeProjection X Z t ∈ closedBall (planeCodeProjection X Z 0) r) :
    dist (planeCodeProjection X Z s) (planeCodeProjection X Z t) =
      (planeWindowChainEDistance T c d X Z s t).toReal := by
  apply le_antisymm (planeCode_dist_le_windowChain T c d X Z s t) ?_
  let q := planeCodeProjection X Z
  let lim : ℝ := (5 / 2) * r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsInside : (s : ℝ) ∈ Icc l u := by
    rw [planeEndWindows_eq_interval ha hb] at hs
    exact ⟨hlb.trans hs.1, hs.2.trans hau⟩
  have hsLabel : -(r : ℝ) ≤ Z s := by
    have h := (abs_label_sub_le_planeCode_dist X Z hTree (s : ℝ) 0).trans (mem_closedBall.mp hsBall)
    rw [hzRoot, sub_zero] at h
    exact (abs_le.mp h).1
  have hWithin (x : ℝ) (hx : dist (q s) (q x) < lim) : x ∈ planeEndWindows T c d := by
    rw [planeEndWindows_eq_interval hc hd]
    by_contra hxOut
    have hxOutside : x ∉ Icc l u := fun h => hxOut ⟨hdl.trans h.1, h.2.trans huc⟩
    have h := planeCode_dist_lower_of_low_cut X Z hX hl hu hHeight hHigh hCommon hTree s x hsInside hxOutside
    change Z s - Z l ≤ dist (q s) (q x) at h
    dsimp [lim] at hx
    linarith only [hsLabel, hLow, h, hx, hr']
  change (planeWindowChainEDistance T c d X Z s t).toReal ≤ dist (q s) (q t)
  by_contra! hWindow
  have hShort : dist (q s) (q t) < lim := by
    have hSum : dist (q s) (q t) ≤ (r : ℝ) + r := (dist_triangle_right _ _ (q 0)).trans
      (add_le_add (mem_closedBall.mp hsBall) (mem_closedBall.mp htBall))
    dsimp [lim]
    linarith only [hSum, hr']
  let bound := min lim (planeWindowChainEDistance T c d X Z s t).toReal
  have hFinite : chainEDistance (planeTreeSame X) (planeCost Z) s t ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost _ _ (s : ℝ) t).trans_lt ENNReal.ofReal_lt_top)
  have hLt : chainEDistance (planeTreeSame X) (planeCost Z) s t < ENNReal.ofReal bound :=
    (ENNReal.lt_ofReal_iff_toReal_lt hFinite).mpr (lt_min hShort hWindow)
  change (⨅ w, ⨅ (_ : CodeChain (planeTreeSame X) (planeCost Z) (s : ℝ) t w), w) < _ at hLt
  obtain ⟨w, hChain, hw⟩ := by simpa only [iInf_lt_iff] using hLt
  have hReal := ENNReal.toReal_lt_of_lt_ofReal hw
  have hWeight := hReal.trans_le (min_le_left _ _ : bound ≤ lim)
  have hStart : dist (q s) (q s) + w.toReal < lim := by simpa only [dist_self, zero_add] using hWeight
  have hCostFin (x y : ℝ) : planeCost Z x y ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSmallChain := shortCodeChain_restrict hCostFin (s : ℝ) lim
    (S := localPlaneTreeSame T c d X) (costB := fun x y => planeCost Z x y)
    (fun x (hx : x ∈ planeEndWindows T c d) => ⟨x, hx⟩) hWithin
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => rfl) hChain (Or.inl hStart) s.property t.property
  have hLocal : planeWindowChainEDistance T c d X Z s t ≤ w := chainEDistance_le _ _ hSmallChain
  exact (not_lt_of_ge (ENNReal.toReal_mono (codeChain_weight_ne_top hCostFin hChain) hLocal))
    (hReal.trans_le (min_le_right _ _ : bound ≤ _))

end WP.V5.Brownian.TangentCoding
