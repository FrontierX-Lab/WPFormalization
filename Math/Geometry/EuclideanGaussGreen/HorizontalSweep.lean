import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal MeasureTheory

namespace WP.Geometry.Classical

/-- All points obtained by translating an element of B along a horizontal segment. -/
def horizontalSweep (B : Set ℂ) (h : ℝ) : Set ℂ :=
  {z | ∃ w ∈ B, ∃ t ∈ Icc 0 h, z = w + (t : ℂ)}

private theorem horizontalSweep_piece_le (B : Set ℂ) (h : ℝ)
    (hB : ediam B ≠ ∞) :
    volume (horizontalSweep B h) ≤
      ENNReal.ofReal (h + Metric.diam B) * ediam B := by
  rcases B.eq_empty_or_nonempty with rfl | hNonempty
  · simp [horizontalSweep]
  have hBounded : Bornology.IsBounded B := by
    by_contra hUnbounded
    exact hB (Metric.ediam_eq_top_iff_unbounded.mpr hUnbounded)
  have hC := hBounded.isCompact_closure
  have hN : (closure B).Nonempty := hNonempty.mono subset_closure
  obtain ⟨x₀, hx₀, hMinX⟩ := hC.exists_isMinOn hN Complex.continuous_re.continuousOn
  obtain ⟨x₁, hx₁, hMaxX⟩ := hC.exists_isMaxOn hN Complex.continuous_re.continuousOn
  obtain ⟨y₀, hy₀, hMinY⟩ := hC.exists_isMinOn hN Complex.continuous_im.continuousOn
  obtain ⟨y₁, hy₁, hMaxY⟩ := hC.exists_isMaxOn hN Complex.continuous_im.continuousOn
  have hDiameter : Metric.diam (closure B) = Metric.diam B := by
    simp only [Metric.diam, Metric.ediam_closure]
  have hWidth (g : ℂ → ℝ) (hg : ∀ u v, g u - g v ≤ dist u v)
      {u v : ℂ} (hu : u ∈ closure B) (hv : v ∈ closure B) :
      g u - g v ≤ Metric.diam B :=
    (hg u v).trans (hDiameter ▸ Metric.dist_le_diam_of_mem hBounded.closure hu hv)
  have hDX : x₁.re - x₀.re ≤ Metric.diam B :=
    hWidth Complex.re (fun u v => by
      rw [dist_eq_norm, ← Complex.sub_re]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm (u - v))) hx₁ hx₀
  have hDY : y₁.im - y₀.im ≤ Metric.diam B :=
    hWidth Complex.im (fun u v => by
      rw [dist_eq_norm, ← Complex.sub_im]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm (u - v))) hy₁ hy₀
  let R : Set (ℝ × ℝ) := Icc x₀.re (x₁.re + h) ×ˢ Icc y₀.im y₁.im
  have hCover : horizontalSweep B h ⊆ Complex.measurableEquivRealProd ⁻¹' R := by
    rintro z ⟨w, hw, t, ht, rfl⟩
    have hwC := subset_closure hw
    change w.re + t ∈ Icc x₀.re (x₁.re + h) ∧ w.im + 0 ∈ Icc y₀.im y₁.im
    have hwL : x₀.re ≤ w.re := hMinX hwC
    have hwR : w.re ≤ x₁.re := hMaxX hwC
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by simpa only [add_zero] using (show w.im ∈ Icc y₀.im y₁.im from
        ⟨hMinY hwC, hMaxY hwC⟩)⟩
  have hPiece : volume R =
      ENNReal.ofReal (x₁.re + h - x₀.re) * ENNReal.ofReal (y₁.im - y₀.im) := by
    change (volume.prod volume) (Icc x₀.re (x₁.re + h) ×ˢ Icc y₀.im y₁.im) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hDiam : ENNReal.ofReal (Metric.diam B) = ediam B := ENNReal.ofReal_toReal hB
  calc
    _ ≤ volume (Complex.measurableEquivRealProd ⁻¹' R) := measure_mono hCover
    _ = volume R := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv R
    _ = _ := hPiece
    _ ≤ ENNReal.ofReal (h + Metric.diam B) * ediam B := by
      rw [← hDiam]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal hDY)

/-- Sharp Lebesgue area bound for a horizontal sweep of an arbitrary set.
The proof uses thin Hausdorff covers and applies without rectifiability. -/
theorem volume_horizontalSweep_le (B : Set ℂ) {h : ℝ} (hh : 0 < h) :
    volume (horizontalSweep B h) ≤ ENNReal.ofReal h * (μH[1] : Measure ℂ) B := by
  classical
  have hStep (δ : ℝ) (hδ : 0 < δ) :
      volume (horizontalSweep B h) ≤ ENNReal.ofReal (h + δ) * (μH[1] : Measure ℂ) B := by
    let C := ENNReal.ofReal (h + δ)
    have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (add_pos hh hδ)).ne'
    have hC_neTop : C ≠ ∞ := ENNReal.ofReal_ne_top
    have hCover (t : ℕ → Set ℂ) (ht : B ⊆ ⋃ n, t n)
        (hDiam : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ) :
        volume (horizontalSweep B h) ≤
          C * ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ) := by
      have hSub : horizontalSweep B h ⊆ ⋃ n, horizontalSweep (t n) h := by
        rintro z ⟨w, hw, x, hx, rfl⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hw)
        exact mem_iUnion.mpr ⟨n, w, hn, x, hx, rfl⟩
      refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : (t n).Nonempty
      · rw [iSup_pos hn, ENNReal.rpow_one]
        have hFin : ediam (t n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDiam n)
        have hd : Metric.diam (t n) ≤ δ := by
          change (ediam (t n)).toReal ≤ δ
          rw [← ENNReal.toReal_ofReal hδ.le]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDiam n)
        exact (horizontalSweep_piece_le (t n) h hFin).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add_right hd h)) le_rfl)
      · have hn' := Set.not_nonempty_iff_eq_empty.mp hn
        simp [hn', horizontalSweep]
    change volume (horizontalSweep B h) ≤ C * (μH[1] : Measure ℂ) B
    rw [mul_comm]
    apply (ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC_neTop)).mp
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup_of_le (ENNReal.ofReal δ) (le_iSup_of_le (ENNReal.ofReal_pos.mpr hδ) ?_)
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun hD => ?_
    apply (ENNReal.div_le_iff_le_mul (.inl hC0) (.inl hC_neTop)).mpr
    rw [mul_comm]
    exact hCover t ht hD
  by_cases hFin : (μH[1] : Measure ℂ) B = ∞
  · rw [hFin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hh).ne']
    exact le_top
  have hContinuous : Continuous (fun δ : ℝ =>
      ENNReal.ofReal (h + δ) * (μH[1] : Measure ℂ) B) :=
    (ENNReal.continuous_mul_const hFin).comp
      (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id))
  have hLim : Tendsto
      (fun δ : ℝ => ENNReal.ofReal (h + δ) * (μH[1] : Measure ℂ) B)
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal h * (μH[1] : Measure ℂ) B)) := by
    have hh' : Tendsto
        (fun δ : ℝ => ENNReal.ofReal (h + δ) * (μH[1] : Measure ℂ) B)
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (h + 0) * (μH[1] : Measure ℂ) B)) :=
      hContinuous.continuousWithinAt
    rwa [add_zero] at hh'
  apply ge_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hStep δ hδ

/-- Opposite sides of an arbitrary set force a point of its frontier on the
connecting segment, including when an endpoint already lies on the frontier. -/
theorem exists_frontier_mem_segment_of_mem_notMem {E : Set ℂ} {u v : ℂ}
    (hu : u ∈ E) (hv : v ∉ E) : ∃ z ∈ frontier E, z ∈ segment ℝ u v := by
  by_contra! h
  have hCover : segment ℝ u v ⊆ interior E ∪ interior Eᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro z hz
    exact fun hzF => h z hzF hz
  have hDisjoint : Disjoint (interior E) (interior Eᶜ) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (interior_subset h₂) (interior_subset h₁))
  cases (convex_segment u v).isPreconnected.subset_or_subset
      isOpen_interior isOpen_interior hDisjoint hCover with
  | inl hLeft => exact hv (interior_subset (hLeft (right_mem_segment ℝ u v)))
  | inr hRight => exact (interior_subset (hRight (left_mem_segment ℝ u v))) hu

end WP.Geometry.Classical
