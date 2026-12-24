import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Connected.Basic

/-! The metric length bound for an arc crossing two open half-collars. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ENNReal

namespace WP.Spectral.RelativeGeodesic

/-- An arc that reaches distance at least `w` from both endpoints has
length at least `2 * w`, using the length in the ambient metric. -/
theorem arc_length_ge_twice_of_middle_distances {Y : Type*} [MetricSpace Y]
    (γ : ℝ → Y) {w t : ℝ} (hw : 0 ≤ w) (ht : t ∈ Icc (0 : ℝ) 1)
    (hleft : w ≤ dist (γ 0) (γ t)) (hright : w ≤ dist (γ t) (γ 1)) :
    ENNReal.ofReal (2 * w) ≤ eVariationOn γ (Icc (0 : ℝ) 1) := by
  rw [two_mul, ENNReal.ofReal_add hw hw]
  have hsplit : eVariationOn γ (Icc (0 : ℝ) t) + eVariationOn γ (Icc t 1) =
      eVariationOn γ (Icc (0 : ℝ) 1) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc γ (s := (univ : Set ℝ)) ht.1 ht.2 (mem_univ t)
  rw [← hsplit]
  apply add_le_add
  · refine (ENNReal.ofReal_le_ofReal hleft).trans ?_
    rw [← edist_dist]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  · refine (ENNReal.ofReal_le_ofReal hright).trans ?_
    rw [← edist_dist]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)

/-- A path from one open half-collar to a disjoint one leaves their union.
When each prescribed ball lies in its collar, the two distances from
the endpoints supply the length bound with no differentiability assumption. -/
theorem arc_length_ge_twice_of_disjoint_collar_neighborhoods {Y : Type*} [MetricSpace Y]
    (γ : ℝ → Y) (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    {left right : Set Y} (hleft : IsOpen left) (hright : IsOpen right)
    (hdis : Disjoint left right) (h₀ : γ 0 ∈ left) (h₁ : γ 1 ∈ right)
    {w : ℝ} (hw : 0 ≤ w) (hball₀ : Metric.ball (γ 0) w ⊆ left)
    (hball₁ : Metric.ball (γ 1) w ⊆ right) :
    ENNReal.ofReal (2 * w) ≤ eVariationOn γ (Icc (0 : ℝ) 1) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have he : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ left ∪ right := by
    by_contra! hall
    have hsub : γ '' Icc (0 : ℝ) 1 ⊆ left ∪ right :=
      image_subset_iff.mpr hall
    have hconn := isPreconnected_Icc.image γ hγ
    have hInLeft := hconn.subset_left_of_subset_union hleft hright hdis hsub
      ⟨γ 0, mem_image_of_mem γ hz, h₀⟩
    exact Set.disjoint_left.mp hdis (hInLeft (mem_image_of_mem γ ho)) h₁
  obtain ⟨t, ht, hnot⟩ := he
  have hl : w ≤ dist (γ t) (γ 0) :=
    le_of_not_gt (fun h => hnot (Or.inl (hball₀ h)))
  have hr : w ≤ dist (γ t) (γ 1) :=
    le_of_not_gt (fun h => hnot (Or.inr (hball₁ h)))
  exact arc_length_ge_twice_of_middle_distances γ hw ht (by rwa [dist_comm]) hr

end WP.Spectral.RelativeGeodesic
