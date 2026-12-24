import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereContourMetric
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Area and root bounds in the same metric that contains the entire
original surface and its retained core. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Metric MeasureTheory
open scoped ENNReal unitInterval

namespace WP.V5.Brownian

private theorem levyProkhorov_le_of_transport_bad_mass
    {A E : Type*} [MeasurableSpace A] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure A) (f g : A → E) (hf : Measurable f) (hg : Measurable g)
    (bad : Set A) (a b : ℝ) (ha : 0 ≤ a)
    (hBad : μ bad ≤ ENNReal.ofReal a)
    (hDist : ∀ w ∉ bad, dist (f w) (g w) ≤ b) :
    levyProkhorovDist (μ.map f) (μ.map g) ≤ max a b := by
  have hq : 0 ≤ max a b := ha.trans (le_max_left a b)
  apply ENNReal.toReal_le_of_le_ofReal hq
  apply levyProkhorovEDist_le_of_forall
  intro ε B hε hεt hB
  have hqε : max a b < ε.toReal := by
    apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.bot_lt.ne' hεt.ne)).mp
    rwa [ENNReal.ofReal_toReal hεt.ne]
  have hBadε : μ bad ≤ ε := hBad.trans
    ((ENNReal.ofReal_le_ofReal ((le_max_left a b).trans hqε.le)).trans_eq
      (ENNReal.ofReal_toReal hεt.ne))
  rw [Measure.map_apply hf hB, Measure.map_apply hg hB,
    Measure.map_apply hf isOpen_thickening.measurableSet,
    Measure.map_apply hg isOpen_thickening.measurableSet]
  constructor
  · refine (measure_mono (t := g ⁻¹' thickening ε.toReal B ∪ bad) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (le_refl _) hBadε))
    intro w hw
    by_cases h : w ∈ bad
    · exact Or.inr h
    · exact Or.inl (mem_thickening_iff.mpr ⟨f w,hw,
        (dist_comm _ _).trans_lt ((hDist w h).trans_lt ((le_max_right a b).trans_lt hqε))⟩)
  · refine (measure_mono (t := f ⁻¹' thickening ε.toReal B ∪ bad) ?_).trans
      ((measure_union_le _ _).trans (add_le_add (le_refl _) hBadε))
    intro w hw
    by_cases h : w ∈ bad
    · exact Or.inr h
    · exact Or.inl (mem_thickening_iff.mpr ⟨g w,hw,
        (hDist w h).trans_lt ((le_max_right a b).trans_lt hqε)⟩)

/-- The retained, augmented, and full surface carriers all have their
original metrics in the same space. The physical area sample is used
for both area comparisons and both root distances. The bad set is
defined using the original distances before constructing the ambient
metric. -/
theorem finite_sphere_full_common_metric_area
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (z : I → X) (p : I → Y) (hp : Function.Surjective p) (hpM : Measurable p)
    (trim : X → X) (hTrim : Measurable trim) (hKeep : ∀ t, z t ∈ range trim)
    (η δ r a : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hr : 0 < r) (ha : 0 ≤ a)
    (hNet : ∀ x ∈ range trim, ∃ j, dist x (z j) ≤ η)
    (hDist : ∀ i j, |dist (z i) (z j) - dist (p i) (p j)| ≤ δ)
    (μ : Measure (I × X)) (time : I × X → I)
    (hBad : μ {w | a < dist w.2 (trim w.2) + dist w.2 (z (time w)) +
      dist (p (time w)) (p w.1)} ≤ ENNReal.ofReal a) :
    ∃ m : MetricSpace (X ⊕ Y),
      let _ : MetricSpace (X ⊕ Y) := m
      let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      let l : X → X ⊕ Y := Sum.inl
      let f : Y → X ⊕ Y := Sum.inr
      let κ := δ/2+r
      let cost (w : I × X) := dist w.2 (trim w.2) + dist w.2 (z (time w)) +
        dist (p (time w)) (p w.1)
      Isometry l ∧ Isometry f ∧ (∀ t, dist (l (z t)) (f (p t)) = κ) ∧
      (∀ w, dist (l w.2) (f (p w.1)) ≤ cost w + κ) ∧
      (∀ w, dist (l (trim w.2)) (f (p w.1)) ≤ cost w + κ) ∧
      (∀ o, hausdorffDist (l '' (range trim ∪ {o})) (range f) ≤ η+κ+dist o (trim o)) ∧
      levyProkhorovDist (μ.map (l ∘ Prod.snd)) (μ.map (f ∘ p ∘ Prod.fst)) ≤ a+κ ∧
      levyProkhorovDist (μ.map (l ∘ trim ∘ Prod.snd)) (μ.map (f ∘ p ∘ Prod.fst)) ≤ a+κ := by
  obtain ⟨m,hL,hR,hCross,hBound,_,hHaus⟩ :=
    finite_sphere_contour_full_common_metric z p hp trim hKeep η δ r hη hδ hr hNet hDist
  let _ : MetricSpace (X ⊕ Y) := m
  let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let _ : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let l : X → X ⊕ Y := Sum.inl
  let f : Y → X ⊕ Y := Sum.inr
  let κ := δ/2+r
  let cost (w : I × X) := dist w.2 (trim w.2) + dist w.2 (z (time w)) +
    dist (p (time w)) (p w.1)
  have hκ : 0 ≤ κ := add_nonneg (div_nonneg hδ (by norm_num)) hr.le
  have hRaw (w : I × X) : dist (l w.2) (f (p w.1)) ≤ cost w + κ := by
    have h := hBound w.2 (p w.1) (time w)
    change dist (l w.2) (f (p w.1)) ≤ dist w.2 (z (time w)) + dist (p (time w)) (p w.1) + κ at h
    dsimp only [cost]
    linarith only [h,dist_nonneg (x:=w.2) (y:=trim w.2)]
  have hProj (w : I × X) : dist (l (trim w.2)) (f (p w.1)) ≤ cost w + κ := by
    have h := hBound (trim w.2) (p w.1) (time w)
    change dist (l (trim w.2)) (f (p w.1)) ≤ dist (trim w.2) (z (time w)) +
      dist (p (time w)) (p w.1) + κ at h
    have hTriangle := dist_triangle (trim w.2) w.2 (z (time w))
    rw [dist_comm (trim w.2) w.2] at hTriangle
    dsimp only [cost]
    linarith only [h,hTriangle]
  have hM (F : I × X → X) (hF : Measurable F)
      (hClose : ∀ w, dist (l (F w)) (f (p w.1)) ≤ cost w + κ) :
      levyProkhorovDist (μ.map (l ∘ F)) (μ.map (f ∘ p ∘ Prod.fst)) ≤ a+κ := by
    have hPull (w : I × X) (hw : w ∉ {w | a < cost w}) :
        dist ((l ∘ F) w) ((f ∘ p ∘ Prod.fst) w) ≤ a+κ :=
      (hClose w).trans (add_le_add (le_of_not_gt hw) (le_refl κ))
    have h := levyProkhorov_le_of_transport_bad_mass μ (l ∘ F) (f ∘ p ∘ Prod.fst)
      (hL.continuous.measurable.comp hF)
      (hR.continuous.measurable.comp (hpM.comp measurable_fst))
      {w | a < cost w} a (a+κ) ha hBad hPull
    exact h.trans (max_le (le_add_of_nonneg_right hκ) le_rfl)
  exact ⟨m,hL,hR,hCross,hRaw,hProj,hHaus,hM Prod.snd measurable_snd hRaw,
    hM (trim ∘ Prod.snd) (hTrim.comp measurable_snd) hProj⟩

end WP.V5.Brownian
