import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeightStrictBrackets

/-! The two excursion cases in BC Proposition 42 give actual repeated
finite vertices arbitrarily close to each distinct interior identified pair. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common

private theorem earlier_lower_of_not_local_min (profile : C(I,ℝ)) {x s t : I}
    (hx : x < s) (hst : s < t) (hNo : ¬ IsLocalMin profile s)
    (hMin : ∀ z ∈ Icc s t, profile s ≤ profile z) :
    ∃ a ∈ Ioo x s, profile a < profile s := by
  by_contra! h
  apply hNo
  filter_upwards [Ioo_mem_nhds hx hst] with z hz
  rcases lt_or_ge z s with hn | hn
  · exact h z ⟨hz.1,hn⟩
  · exact hMin z ⟨hn,hz.2.le⟩

private theorem later_lower_of_not_local_min (profile : C(I,ℝ)) {s t x : I}
    (hst : s < t) (hx : t < x) (hNo : ¬ IsLocalMin profile t)
    (hMin : ∀ z ∈ Icc s t, profile t ≤ profile z) :
    ∃ b ∈ Ioo t x, profile b < profile t := by
  by_contra! h
  apply hNo
  filter_upwards [Ioo_mem_nhds hst hx] with z hz
  rcases lt_or_ge t z with hn | hn
  · exact h z ⟨hn,hz.2⟩
  · exact hMin z ⟨hz.1.le,hn⟩

/-- The original discrete height converging uniformly to an excursion
with distinct local-minimum values realizes each distinct interior CRT
identification by exact visits of an actual finite vertex. -/
theorem eventually_original_spine_same_vertex_of_excursion_identification
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (profile : C(I,ℝ))
    (hHeight : Tendsto (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n).val)) atTop (𝓝 profile))
    (hDistinct : ∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
      a ≠ b → IsLocalMin profile a → IsLocalMin profile b → profile a ≠ profile b)
    (s t x₀ x₁ y₀ y₁ : I) (hs : s ∈ Ioo x₀ x₁) (ht : t ∈ Ioo y₀ y₁) (hst : s < t)
    (hEnds : profile s = profile t) (hMin : ∀ z ∈ Icc s t, profile s ≤ profile z) :
    ∀ᶠ n in atTop,
      ∃ (i j : ℕ) (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length)
        (hj : j ≤ (finiteContourOppositeVisits (tree n).val).length),
        finiteOriginIndexedSpineTime (tree n) i hi ∈ Ioo x₀ x₁ ∧
        finiteOriginIndexedSpineTime (tree n) j hj ∈ Ioo y₀ y₁ ∧
        finiteOriginIndexedSpineVertex (tree n) i = finiteOriginIndexedSpineVertex (tree n) j := by
  by_cases hStrict : ∀ z ∈ Ioo s t, profile s < profile z
  · obtain ⟨p,hsp,hPT⟩ := exists_between (lt_min hs.2 hst)
    have hpt : p < t := hPT.trans_le (min_le_right _ _)
    obtain ⟨q,hPQ,hqt⟩ := exists_between (max_lt hpt ht.1)
    have hpq : p < q := (le_max_left _ _).trans_lt hPQ
    have hp : p ∈ Ioo x₀ x₁ := ⟨hs.1.trans hsp,hPT.trans_le (min_le_left _ _)⟩
    have hq : q ∈ Ioo y₀ y₁ := ⟨(le_max_right _ _).trans_lt hPQ,hqt.trans ht.2⟩
    obtain ⟨m,hm,hM⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpq.le) profile.continuous.continuousOn
    have hMm := hStrict m ⟨hsp.trans_le hm.1,hm.2.trans_lt hqt⟩
    let c := (profile s+profile m)/2
    have hsc : profile s < c := by dsimp only [c]; linarith only [hMm]
    have htc : profile t < c := hEnds ▸ hsc
    have hC (z : I) (hz : z ∈ Icc p q) : c < profile z := by
      have hh : profile m ≤ profile z := hM hz
      dsimp only [c]
      linarith only [hMm,hh]
    exact eventually_original_spine_same_vertex_visits_of_strict_height tree hSize profile hHeight
      x₀ x₁ y₀ y₁ s p q t hs hp hq ht hsp hpq hqt c hsc htc hC
  · push Not at hStrict
    obtain ⟨u,hu,huMin⟩ := hStrict
    have heq : profile u = profile s := le_antisymm huMin (hMin u ⟨hu.1.le,hu.2.le⟩)
    have hLocal : IsLocalMin profile u := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with z hz
      exact heq ▸ hMin z ⟨hz.1.le,hz.2.le⟩
    have hs' : s ∈ Ioo (0:I) 1 := ⟨x₀.property.1.trans_lt hs.1,hs.2.trans_le x₁.property.2⟩
    have ht' : t ∈ Ioo (0:I) 1 := ⟨y₀.property.1.trans_lt ht.1,ht.2.trans_le y₁.property.2⟩
    have hu' : u ∈ Ioo (0:I) 1 := ⟨hs'.1.trans hu.1,hu.2.trans ht'.2⟩
    have hNoS : ¬ IsLocalMin profile s := fun h =>
      hDistinct s u hs' hu' hu.1.ne h hLocal heq.symm
    have hNoT : ¬ IsLocalMin profile t := fun h =>
      hDistinct t u ht' hu' hu.2.ne.symm h hLocal (hEnds.symm.trans heq.symm)
    obtain ⟨a,ha,hA⟩ := earlier_lower_of_not_local_min profile hs.1 hst hNoS hMin
    obtain ⟨b,hb,hB⟩ := later_lower_of_not_local_min profile hst ht.2 hNoT
      (fun z hz => hEnds ▸ hMin z hz)
    have ha' : a ∈ Ioo x₀ x₁ := ⟨ha.1,ha.2.trans hs.2⟩
    have hb' : b ∈ Ioo y₀ y₁ := ⟨ht.1.trans hb.1,hb.2⟩
    have hMax : max (profile a) (profile b) < profile s := max_lt hA (hB.trans_eq hEnds.symm)
    let c := (max (profile a) (profile b)+profile s)/2
    have hc : max (profile a) (profile b) < c := by dsimp only [c]; linarith only [hMax]
    have hc' : c < profile s := by dsimp only [c]; linarith only [hMax]
    exact eventually_original_spine_same_vertex_visits_of_strict_height tree hSize profile hHeight
      x₀ x₁ y₀ y₁ a s t b ha' hs ht hb' ha.2 hst hb.1 c
      ((le_max_left _ _).trans_lt hc) ((le_max_right _ _).trans_lt hc)
      (fun z hz => hc'.trans_le (hMin z hz))

end WP.V5.Brownian.BC
