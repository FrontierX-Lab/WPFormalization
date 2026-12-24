import Papers.WP.Proof.Geometry.V5PointedMeasured
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.MeasuredGeometry

/-- In a proper carrier, some strictly larger closed ball lies in any
prescribed open neighborhood of the original ball. -/
theorem exists_closedBall_subset_thickening (X : ProperPointedMeasured) (r : ℝ)
    (ε : ℝ) (hε : 0 < ε) : ∃ t > r, closedBall X.root t ⊆ thickening ε (closedBall X.root r) := by
  let C := closedBall X.root (r + 1) \ thickening ε (closedBall X.root r)
  have hC : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_closedBall.inter isOpen_thickening.isClosed_compl) sdiff_subset
  by_cases hNonempty : C.Nonempty
  · obtain ⟨x,hx,hMin⟩ := hC.exists_isMinOn hNonempty
      (continuous_id.dist continuous_const : Continuous (fun y : X => dist y X.root)).continuousOn
    have hxFar : r < dist x X.root := by
      apply lt_of_not_ge
      intro h
      exact hx.2 (mem_thickening_iff.mpr ⟨x,mem_closedBall.mpr h,by simpa using hε⟩)
    let t := min (r + 1) ((r + dist x X.root) / 2)
    have ht : r < t := lt_min (lt_add_one _) (by linarith)
    refine ⟨t,ht,?_⟩
    intro y hy
    by_contra h
    have hyC : y ∈ C := ⟨closedBall_subset_closedBall (min_le_left _ _) hy,h⟩
    have hLower := hMin hyC
    have hUpper := (mem_closedBall.mp hy).trans (min_le_right (r + 1) ((r + dist x X.root) / 2))
    change dist x X.root ≤ dist y X.root at hLower
    linarith
  · refine ⟨r + 1,lt_add_one _,?_⟩
    intro y hy
    by_contra h
    exact hNonempty ⟨y,⟨hy,h⟩⟩

/-- The lost physical mass between nested compact balls vanishes from
larger radii, with no regularity assumption on a ball sphere. -/
theorem exists_closedBall_shell_mass_lt (X : ProperPointedMeasured) (r : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ t > r, X.measure (closedBall X.root t \ closedBall X.root r) < ε := by
  let S (t : ℝ) := closedBall X.root t \ closedBall X.root r
  have hFinite : X.measure (S (r + 1)) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt
      ((isCompact_closedBall X.root (r + 1)).measure_lt_top (μ := X.measure))).ne
  have h := tendsto_measure_biInter_gt (μ := X.measure) (s := S) (a := r)
    (fun _ _ => (isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet).nullMeasurableSet)
    (fun _ _ _ hj => sdiff_subset_sdiff_left (closedBall_subset_closedBall hj))
    ⟨r + 1,lt_add_one _,hFinite⟩
  have hEmpty : (⋂ t, ⋂ (_ : r < t), S t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_iInter] at hx
    have hxFar : r < dist x X.root := lt_of_not_ge fun hxr => (hx (r + 1) (lt_add_one r)).2 (mem_closedBall.mpr hxr)
    obtain ⟨t,ht₁,ht₂⟩ := exists_between hxFar
    exact (not_le_of_gt ht₂) (mem_closedBall.mp (hx t ht₁).1)
  rw [hEmpty,measure_empty] at h
  obtain ⟨t,ht,hM⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨t,ht,hM⟩

end WP.V5.MeasuredGeometry
