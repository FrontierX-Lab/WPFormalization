import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteLabelBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ShortContourChains
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowMetricBound

/-! On the finite side of CLG Lemma 5, short chains stay in the larger
end windows and use the literal label legs in formula (10). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Metric
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private def finiteContourDist {T : ℝ} (e z : C(ℝ, ℝ)) (x y : Icc 0 T) : ℝ :=
  dist (finiteCodeProjection T e z x) (finiteCodeProjection T e z y)

private theorem short_finiteCodeChain_restrict {T c d : ℝ} (e z : C(ℝ, ℝ))
    (origin : Icc 0 T) (cutoff : ℝ)
    (hWithin : ∀ x, finiteContourDist e z origin x < cutoff → (x : ℝ) ∈ finiteEndWindows T c d)
    (hLeg : ∀ x y : Icc 0 T, (x : ℝ) ∈ finiteEndWindows T c d → (y : ℝ) ∈ finiteEndWindows T c d →
      finiteContourDist e z origin x < cutoff → finiteContourDist e z origin y < cutoff →
      (finiteCost T z x y).toReal < cutoff → finiteCost T z x y = windowLabelCost T c z x y)
    {x y : Icc 0 T} {w : ℝ≥0∞} (hChain : CodeChain (finiteTreeSame T e) (finiteCost T z) x y w)
    (hNear : finiteContourDist e z origin x + w.toReal < cutoff ∨ finiteContourDist e z origin y + w.toReal < cutoff)
    (hx : (x : ℝ) ∈ finiteEndWindows T c d) (hy : (y : ℝ) ∈ finiteEndWindows T c d) :
    CodeChain (localFiniteTreeSame T c d e) (fun s t => windowLabelCost T c z s t) ⟨x, hx⟩ ⟨y, hy⟩ w := by
  exact shortCodeChain_restrict (R := finiteTreeSame T e) (cost := finiteCost T z)
    (fun _ _ => ENNReal.ofReal_ne_top) origin cutoff
    (S := localFiniteTreeSame T c d e) (costB := fun s t => windowLabelCost T c z s t)
    (fun u (hu : (u : ℝ) ∈ finiteEndWindows T c d) => ⟨u, hu⟩)
    hWithin (fun _ _ _ _ h => h) hLeg hChain hNear hx hy

/-- The finite chain formula (10) on the original nested contour windows.
The second low ancestor cut excludes the large middle interval from the
short chains, and a third low label selects the required circular arcs. -/
theorem finiteWindowChain_dist_eq_of_low_cuts {T a b c d : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hcd : c < d) (hd : d ≤ T) (e z : C(ℝ, ℝ)) (hzRoot : z 0 = 0)
    (hTreeLabels : ∀ x y, finiteTreeSame T e x y → z x = z y)
    (radius : ℝ≥0) (hRadius : 0 < radius)
    (l m : Icc 0 T) (hal : a ≤ (l : ℝ)) (hlc : (l : ℝ) ≤ c) (hdm : d ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b)
    (hHeight : e l = e m) (hAbove : ∀ u ∈ Ioo (l : ℝ) m, e l < e u)
    (hLabel : z l = z m) (hLow : z l ≤ -10 * (radius : ℝ))
    (hDeep : ∃ u ∈ Icc c d, z u ≤ -10 * (radius : ℝ))
    (s t : finiteEndWindows T c d) (hSmall : (s : ℝ) ∈ finiteEndWindows T a b)
    (hs : realFiniteCodeProjection T hT e z s ∈ closedBall (realFiniteCodeProjection T hT e z 0) radius)
    (ht : realFiniteCodeProjection T hT e z t ∈ closedBall (realFiniteCodeProjection T hT e z 0) radius) :
    dist (realFiniteCodeProjection T hT e z s) (realFiniteCodeProjection T hT e z t) =
      (finiteWindowChainEDistance T c d e z s t).toReal := by
  apply le_antisymm (finiteCode_dist_le_windowChain hc hcd hd hT e z s t) ?_
  let root : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let s₀ : Icc 0 T := ⟨s, finiteEndWindows_subset_duration hc hcd hd s.property⟩
  let t₀ : Icc 0 T := ⟨t, finiteEndWindows_subset_duration hc hcd hd t.property⟩
  have hCoord (u : Icc 0 T) : realFiniteCodeProjection T hT e z u = finiteCodeProjection T e z u := by
    unfold realFiniteCodeProjection
    rw [clampedFiniteTime_mem T hT u]
  have hsRoot : finiteContourDist e z s₀ root ≤ radius := by
    simpa only [finiteContourDist, ← hCoord s₀, ← hCoord root] using mem_closedBall.mp hs
  have htRoot : finiteContourDist e z t₀ root ≤ radius := by
    simpa only [finiteContourDist, ← hCoord t₀, ← hCoord root] using mem_closedBall.mp ht
  have hStart : -(radius : ℝ) ≤ z s₀ := by
    have hAbs := (abs_label_sub_le_finiteCode_dist e z hTreeLabels s₀ root).trans hsRoot
    change |z s₀ - z 0| ≤ radius at hAbs
    rw [hzRoot, sub_zero] at hAbs
    exact (abs_le.mp hAbs).1
  have hRadius' : (0 : ℝ) < radius := by exact_mod_cast hRadius
  let lim : ℝ := (5 / 2) * radius
  have hOutside : (s₀ : ℝ) ∉ Ioo (l : ℝ) m := by
    intro hIn
    rcases hSmall with h | h
    · exact (not_lt_of_ge (h.2.trans hal)) hIn.1
    · exact (not_lt_of_ge (hmb.trans h.1)) hIn.2
  have hWithin (u : Icc 0 T) (hu : finiteContourDist e z s₀ u < lim) :
      (u : ℝ) ∈ finiteEndWindows T c d := by
    rcases le_or_gt (u : ℝ) c with h | h
    · exact Or.inl ⟨u.property.1, h⟩
    · refine Or.inr ⟨?_, u.property.2⟩
      by_contra! h'
      have hEnter : (u : ℝ) ∈ Ioo (l : ℝ) m := ⟨hlc.trans_lt h, h'.trans_le hdm⟩
      have hFar := finiteCode_dist_lower_of_low_cut e z l m hHeight hAbove hLabel hTreeLabels s₀ u hOutside hEnter
      change z s₀ - z l ≤ finiteContourDist e z s₀ u at hFar
      dsimp [lim] at hu
      linarith only [hFar, hLow, hStart, hu, hRadius']
  have hNearLabel (u : Icc 0 T) (hu : finiteContourDist e z s₀ u < lim) : -(7 / 2) * (radius : ℝ) ≤ z u := by
    have hAbs := abs_label_sub_le_finiteCode_dist e z hTreeLabels s₀ u
    have hSub := (abs_le.mp hAbs).2
    change z s₀ - z u ≤ finiteContourDist e z s₀ u at hSub
    dsimp [lim] at hu
    linarith only [hSub, hu, hStart]
  have hLeg (x y : Icc 0 T) (hx : (x : ℝ) ∈ finiteEndWindows T c d) (hy : (y : ℝ) ∈ finiteEndWindows T c d)
      (hxNear : finiteContourDist e z s₀ x < lim) (hyNear : finiteContourDist e z s₀ y < lim)
      (hLen : (finiteCost T z x y).toReal < lim) : finiteCost T z x y = windowLabelCost T c z x y := by
    rw [finiteCost, ENNReal.toReal_ofReal (circleLabelCost_nonneg T z z.continuous x y)] at hLen
    exact finiteCost_eq_windowLabelCost_of_short_leg hRadius' hc hcd hd z hDeep x y hx hy
      (hNearLabel x hxNear) (hNearLabel y hyNear) hLen
  rw [hCoord s₀, hCoord t₀]
  change (finiteWindowChainEDistance T c d e z s t).toReal ≤ finiteContourDist e z s₀ t₀
  by_contra! hWindow
  have hShort : finiteContourDist e z s₀ t₀ < lim := by
    have hSum : finiteContourDist e z s₀ t₀ ≤ (radius : ℝ) + radius :=
      (dist_triangle_right _ _ _).trans (add_le_add hsRoot htRoot)
    dsimp [lim]
    linarith only [hSum, hRadius']
  let bound := min lim (finiteWindowChainEDistance T c d e z s t).toReal
  have hFin : chainEDistance (finiteTreeSame T e) (finiteCost T z) s₀ t₀ ≠ ⊤ :=
    ne_of_lt ((chainEDistance_le_labelCost _ _ s₀ t₀).trans_lt ENNReal.ofReal_lt_top)
  have hLt : chainEDistance (finiteTreeSame T e) (finiteCost T z) s₀ t₀ < ENNReal.ofReal bound :=
    (ENNReal.lt_ofReal_iff_toReal_lt hFin).mpr (lt_min hShort hWindow)
  change (⨅ w, ⨅ (_ : CodeChain (finiteTreeSame T e) (finiteCost T z) s₀ t₀ w), w) < _ at hLt
  obtain ⟨w, hChain, hw⟩ := by simpa only [iInf_lt_iff] using hLt
  have hwReal := ENNReal.toReal_lt_of_lt_ofReal hw
  have hwShort := hwReal.trans_le (min_le_left _ _ : bound ≤ lim)
  have hRooted : finiteContourDist e z s₀ s₀ + w.toReal < lim := by
    simpa only [finiteContourDist, dist_self, zero_add] using hwShort
  have hA := short_finiteCodeChain_restrict e z s₀ lim hWithin hLeg hChain (Or.inl hRooted) s.property t.property
  have hLocal : finiteWindowChainEDistance T c d e z s t ≤ w := chainEDistance_le _ _ hA
  exact (not_lt_of_ge (ENNReal.toReal_mono (codeChain_weight_ne_top (fun _ _ => ENNReal.ofReal_ne_top) hChain) hLocal))
    (hwReal.trans_le (min_le_right _ _ : bound ≤ _))

end WP.V5.Brownian.TangentCoding
