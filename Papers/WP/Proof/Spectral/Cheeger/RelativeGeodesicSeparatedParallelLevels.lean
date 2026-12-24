import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

/-! A compact connected contour avoiding finitely many existing
parallel levels admits a new level in the same gap. -/

noncomputable section
set_option autoImplicit false
open Set Function Metric

namespace WP.Spectral.RelativeGeodesic

private theorem exists_separated_level_above_prior
    (B : Finset ℝ) (U J : Set ℝ) (hU : IsOpen U) (hBU : (B : Set ℝ) ⊆ U)
    (hCompact : IsCompact J) (hConnected : IsPreconnected J) (hDis : Disjoint J (B : Set ℝ))
    (x : ℝ) (hx : x ∈ J) (hBelow : ∃ r ∈ B, r < x) :
    ∃ R ∈ U, J ⊆ Ioi R ∧
      ∀ r ∈ B, (r < R ∧ J ⊆ Ioi r) ∨ (R < r ∧ J ⊆ Iio r) := by
  classical
  let L := B.filter (fun r => r < x)
  have hL : L.Nonempty := by
    obtain ⟨r,hr,hrx⟩ := hBelow
    exact ⟨r,Finset.mem_filter.mpr ⟨hr,hrx⟩⟩
  let a := L.max' hL
  have haL : a ∈ L := Finset.max'_mem L hL
  have haB : a ∈ B := (Finset.mem_filter.mp haL).1
  have hax : a < x := (Finset.mem_filter.mp haL).2
  have hSides (r : ℝ) (hr : r ∈ B) : J ⊆ Iio r ∨ J ⊆ Ioi r := by
    apply hConnected.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr (fun t (ht : t < r) (ht' : r < t) => lt_irrefl _ (ht.trans ht')))
    intro t ht
    have hn : t ≠ r := by
      intro he
      have hh : r ∈ J := he ▸ ht
      exact disjoint_left.mp hDis hh hr
    exact lt_or_gt_of_ne hn
  have haSide : J ⊆ Ioi a := (hSides a haB).resolve_left (fun h => hax.not_gt (h hx))
  obtain ⟨m,hm,hmMin⟩ := hCompact.exists_isMinOn ⟨x,hx⟩ continuous_id.continuousOn
  have ham : a < m := haSide hm
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU a (hBU haB)
  let d := min (ε/2) ((m-a)/2)
  let R := a+d
  have hd : 0 < d := lt_min (half_pos hε) (half_pos (sub_pos.mpr ham))
  have hDa : d ≤ ε/2 := min_le_left _ _
  have hDm : d ≤ (m-a)/2 := min_le_right _ _
  have hR : R ∈ U := by
    apply hBall
    rw [mem_ball,Real.dist_eq,show R-a=d by dsimp [R]; ring,abs_of_pos hd]
    linarith only [hDa,hε]
  have hRm : R < m := by dsimp [R]; linarith only [hDm,ham]
  have hRa : a < R := lt_add_of_pos_right _ hd
  have hJ : J ⊆ Ioi R := fun _ hy => hRm.trans_le (hmMin hy)
  refine ⟨R,hR,hJ,?_⟩
  intro r hr
  by_cases hrx : r < x
  · have hra : r ≤ a := Finset.le_max' L r (Finset.mem_filter.mpr ⟨hr,hrx⟩)
    exact Or.inl ⟨hra.trans_lt hRa,fun _ hy => hra.trans_lt (haSide hy)⟩
  · have hxr : x < r := lt_of_le_of_ne (le_of_not_gt hrx) (fun he => disjoint_left.mp hDis hx (he.symm ▸ hr))
    exact Or.inr ⟨(hJ hx).trans hxr,(hSides r hr).resolve_right (fun h => hxr.not_gt (h hx))⟩

/-- In the gap containing a nonempty compact connected set, one can
choose an additional separating level near an existing level. Every
existing level stays strictly on its old side of both sets. -/
theorem exists_new_level_in_same_finite_parallel_gap
    (B : Finset ℝ) (hB : B.Nonempty) (U J : Set ℝ) (hU : IsOpen U) (hBU : (B : Set ℝ) ⊆ U)
    (hCompact : IsCompact J) (hConnected : IsPreconnected J) (hJ : J.Nonempty)
    (hDis : Disjoint J (B : Set ℝ)) :
    ∃ R ∈ U, (J ⊆ Iio R ∨ J ⊆ Ioi R) ∧
      ∀ r ∈ B, (r < R ∧ J ⊆ Ioi r) ∨ (R < r ∧ J ⊆ Iio r) := by
  classical
  obtain ⟨x,hx⟩ := hJ
  by_cases hBelow : ∃ r ∈ B, r < x
  · obtain ⟨R,hR,hJ,hS⟩ := exists_separated_level_above_prior B U J hU hBU hCompact hConnected hDis x hx hBelow
    exact ⟨R,hR,Or.inr hJ,hS⟩
  · let negReal : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
    let B' := B.image negReal
    let U' := negReal '' U
    let J' := negReal '' J
    have hBU' : (B' : Set ℝ) ⊆ U' := by
      intro r hr
      change r ∈ B' at hr
      obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hr
      exact ⟨s,hBU hs,he⟩
    have hDis' : Disjoint J' (B' : Set ℝ) := by
      rw [show (B' : Set ℝ) = negReal '' (B : Set ℝ) from Finset.coe_image]
      exact disjoint_image_of_injective negReal.injective hDis
    have hOne : ∃ r ∈ B', r < -x := by
      obtain ⟨r,hr⟩ := hB
      have hxr : x < r := lt_of_le_of_ne (le_of_not_gt (fun he => hBelow ⟨r,hr,he⟩))
        (fun he => disjoint_left.mp hDis hx (he.symm ▸ hr))
      exact ⟨-r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,neg_lt_neg hxr⟩
    obtain ⟨R,hR,hJ,hS⟩ := exists_separated_level_above_prior B' U' J' (negReal.isOpenMap _ hU)
      hBU' (hCompact.image negReal.continuous) (hConnected.image _ negReal.continuous.continuousOn)
      hDis' (-x) ⟨x,hx,rfl⟩ hOne
    refine ⟨-R,?_,Or.inl ?_,?_⟩
    · obtain ⟨u,hu,he⟩ := hR
      change -u = R at he
      simpa only [← he,neg_neg] using hu
    · intro y hy
      have h : R < -y := hJ (show -y ∈ J' from ⟨y,hy,rfl⟩)
      change y < -R
      simpa only [neg_neg] using neg_lt_neg h
    · intro r hr
      rcases hS (-r) (Finset.mem_image.mpr ⟨r,hr,rfl⟩) with ⟨he,hGap⟩ | ⟨he,hGap⟩
      · right
        refine ⟨by simpa only [neg_neg] using neg_lt_neg he,?_⟩
        intro y hy
        have h : -r < -y := hGap (show -y ∈ J' from ⟨y,hy,rfl⟩)
        exact neg_lt_neg_iff.mp h
      · left
        refine ⟨by simpa only [neg_neg] using neg_lt_neg he,?_⟩
        intro y hy
        have h : -y < -r := hGap (show -y ∈ J' from ⟨y,hy,rfl⟩)
        exact neg_lt_neg_iff.mp h

/-- If the admissible target set reaches arbitrarily low levels, one
can always place the target below the entire connected contour while
keeping every existing level on the same side. -/
theorem exists_lower_level_in_same_finite_parallel_gap
    (B : Finset ℝ) (U J : Set ℝ) (hU : IsOpen U) (hBU : (B : Set ℝ) ⊆ U)
    (hLow : ∀ a : ℝ, ∃ R ∈ U, R < a)
    (hCompact : IsCompact J) (hConnected : IsPreconnected J) (hJ : J.Nonempty)
    (hDis : Disjoint J (B : Set ℝ)) :
    ∃ R ∈ U, J ⊆ Ioi R ∧
      ∀ r ∈ B, (r < R ∧ J ⊆ Ioi r) ∨ (R < r ∧ J ⊆ Iio r) := by
  obtain ⟨x, hx⟩ := hJ
  by_cases hBelow : ∃ r ∈ B, r < x
  · exact exists_separated_level_above_prior B U J hU hBU hCompact hConnected hDis x hx hBelow
  obtain ⟨m, hm, hMin⟩ := hCompact.exists_isMinOn ⟨x, hx⟩ continuous_id.continuousOn
  obtain ⟨R, hR, hRm⟩ := hLow m
  have hLower : J ⊆ Ioi R := fun _ ht => hRm.trans_le (hMin ht)
  refine ⟨R, hR, hLower, ?_⟩
  intro r hr
  have hxr : x < r := lt_of_le_of_ne
    (le_of_not_gt (fun h => hBelow ⟨r, hr, h⟩))
    (fun he => disjoint_left.mp hDis hx (he.symm ▸ hr))
  have hSide : J ⊆ Iio r := by
    refine (hConnected.subset_or_subset isOpen_Iio isOpen_Ioi ?_ ?_).resolve_right
      (fun hs => hxr.not_gt (hs hx))
    · exact disjoint_left.mpr (fun t (ht : t < r) (ht' : r < t) => lt_irrefl _ (ht.trans ht'))
    · intro t ht
      exact lt_or_gt_of_ne (fun (he : t = r) => disjoint_left.mp hDis (he ▸ ht) hr)
  exact Or.inr ⟨(hLower hx).trans hxr, hSide⟩

end WP.Spectral.RelativeGeodesic
