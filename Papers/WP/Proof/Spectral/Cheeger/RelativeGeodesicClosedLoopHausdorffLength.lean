import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BoundaryStraightening

/-! The original metric length is exactly the one-dimensional Hausdorff
measure on the trace of a simple closed loop. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open scoped ENNReal
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- Travelling a metric curve with the accumulated variation as parameter
is one-Lipschitz on the range of that parameter. -/
theorem closedLoop_trace_hausdorff_one_le_length {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : ClosedLoop X) :
    (Measure.hausdorffMeasure 1 : Measure X) f.trace ≤ f.length := by
  classical
  by_cases hTop : f.length = ⊤
  · rw [hTop]
    exact le_top
  let V (t : unitInterval) := eVariationOn f.map (Icc 0 t)
  let σ (t : unitInterval) := (V t).toReal
  have hV (t : unitInterval) : V t ≤ f.length := eVariationOn.mono f.map (subset_univ _)
  have hVNe (t : unitInterval) : V t ≠ ⊤ := ne_top_of_le_ne_top hTop (hV t)
  have hUpper (t : unitInterval) : σ t ≤ f.length.toReal := ENNReal.toReal_mono hTop (hV t)
  have hIncr (a b : unitInterval) (hab : a ≤ b) :
      dist (f.map a) (f.map b) ≤ σ b - σ a := by
    have hPart : V a + eVariationOn f.map (Icc a b) = V b := by
      simpa only [V,univ_inter] using
        (eVariationOn.Icc_add_Icc f.map (s := (univ : Set unitInterval)) a.property.1 hab (mem_univ a))
    have hPartNe : eVariationOn f.map (Icc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top hTop (eVariationOn.mono f.map (subset_univ _))
    have hm := congrArg ENNReal.toReal hPart
    rw [ENNReal.toReal_add (hVNe a) hPartNe] at hm
    have hDist : edist (f.map a) (f.map b) ≤ eVariationOn f.map (Icc a b) :=
      eVariationOn.edist_le f.map (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    have hReal := ENNReal.toReal_mono hPartNe hDist
    rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hReal
    change σ a + (eVariationOn f.map (Icc a b)).toReal = σ b at hm
    linarith only [hReal,hm]
  have hDist (a b : unitInterval) : dist (f.map a) (f.map b) ≤ dist (σ a) (σ b) := by
    rw [Real.dist_eq]
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm]
      exact (hIncr a b hab).trans (le_abs_self _)
    · rw [dist_comm]
      exact (hIncr b a hba).trans (le_abs_self _)
  let t (s : ℝ) : unitInterval := if h : s ∈ range σ then Classical.choose h else 0
  have ht (s : ℝ) (hs : s ∈ range σ) : σ (t s) = s := by
    dsimp only [t]
    rw [dite_eq_left hs]
    exact Classical.choose_spec hs
  let q (s : ℝ) := f.map (t s)
  have hLip : LipschitzOnWith 1 q (range σ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    change dist (f.map (t a)) (f.map (t b)) ≤ ((1 : NNReal) : ℝ) * dist a b
    simpa only [ht a ha,ht b hb,NNReal.coe_one,one_mul] using hDist (t a) (t b)
  have hTrace : q '' range σ = f.trace := by
    apply Subset.antisymm
    · rintro _ ⟨s,_,rfl⟩
      exact mem_range_self (t s)
    · rintro x ⟨a,rfl⟩
      refine ⟨σ a,mem_range_self a,?_⟩
      apply dist_eq_zero.mp
      change dist (f.map (t (σ a))) (f.map a) = 0
      have hh := hDist (t (σ a)) a
      rw [ht _ (mem_range_self a),dist_self] at hh
      exact le_antisymm hh dist_nonneg
  have hInterval : range σ ⊆ Icc 0 f.length.toReal := by
    rintro _ ⟨t,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,hUpper t⟩
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure X) (q '' range σ) := by rw [hTrace]
    _ ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) (range σ) := by
      simpa only [ENNReal.coe_one,ENNReal.rpow_one,one_mul] using
        (hLip.hausdorffMeasure_image_le (d := 1) zero_le_one)
    _ ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) (Icc 0 f.length.toReal) := measure_mono hInterval
    _ = f.length := by rw [hausdorffMeasure_real,Real.volume_Icc,sub_zero,ENNReal.ofReal_toReal hTop]

/-- The length of one actual simple closed contour, without counting its
common endpoint twice. -/
theorem simple_closedLoop_length_eq_trace_hausdorff_one {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : ClosedLoop X) (hf : f.Simple) :
    f.length = (Measure.hausdorffMeasure 1 : Measure X) f.trace :=
  le_antisymm (WP.V5.Local.ConformalWitness.AnchoredHull.simple_closedLoop_length_le_trace_h1 f hf)
    (closedLoop_trace_hausdorff_one_le_length f)

end WP.Spectral.RelativeGeodesic
