import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWaistSubarc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicHalfCollarPath

/-! The metric cost of surviving proper arcs in Step 2 uses the same
interior Hausdorff length as the rest of the comparison. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain

/-- Add the lengths on the two sides of a point on a simple arc. The
intersection consists of its common endpoint, of zero Hausdorff length. -/
private theorem arc_hausdorff_length_ge_twice_of_middle_distances
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (a : C(I, X)) (ha : Function.Injective a) {t : I} {w : ℝ} (hw : 0 ≤ w)
    (hleft : w ≤ dist (a 0) (a t)) (hright : w ≤ dist (a t) (a 1)) :
    ENNReal.ofReal (2 * w) ≤ (Measure.hausdorffMeasure 1 : Measure X) (range a) := by
  let ν : Measure X := Measure.hausdorffMeasure 1
  let A := a '' Icc (0 : I) t
  let B := a '' Icc t (1 : I)
  have hA : IsPreconnected A := isPreconnected_Icc.image a a.continuous.continuousOn
  have hB : IsPreconnected B := isPreconnected_Icc.image a a.continuous.continuousOn
  have hBm : MeasurableSet B := (isCompact_Icc.image a.continuous).measurableSet
  have ht₀ : (0 : I) ≤ t := t.property.1
  have ht₁ : t ≤ (1 : I) := t.property.2
  have hLA := ofReal_dist_le_hausdorff_one_of_isPreconnected A hA
    (x := a 0) (y := a t) ⟨0, left_mem_Icc.mpr ht₀, rfl⟩ ⟨t, right_mem_Icc.mpr ht₀, rfl⟩
  have hLB := ofReal_dist_le_hausdorff_one_of_isPreconnected B hB
    (x := a t) (y := a 1) ⟨t, left_mem_Icc.mpr ht₁, rfl⟩ ⟨1, right_mem_Icc.mpr ht₁, rfl⟩
  have _ : NullSingletonClass ν := Measure.nullSingletonClass_hausdorff X (by norm_num)
  have hSub : A ∩ B ⊆ {a t} := by
    rintro _ ⟨⟨s, hs, rfl⟩, u, hu, he⟩
    have hsu : u = s := ha he
    subst u
    have hst : s = t := le_antisymm hs.2 hu.1
    rw [hst]
    exact mem_singleton _
  have hAE : AEDisjoint ν A B := measure_mono_null hSub (measure_singleton _ : ν {a t} = 0)
  have hAdd : ν (A ∪ B) = ν A + ν B := measure_union₀ hBm.nullMeasurableSet hAE
  have hRange : A ∪ B ⊆ range a :=
    union_subset (image_subset_range _ _) (image_subset_range _ _)
  rw [show 2 * w = w + w by ring, ENNReal.ofReal_add hw hw]
  calc
    _ ≤ ν A + ν B :=
      add_le_add ((ENNReal.ofReal_le_ofReal hleft).trans hLA)
        ((ENNReal.ofReal_le_ofReal hright).trans hLB)
    _ = ν (A ∪ B) := hAdd.symm
    _ ≤ ν (range a) := measure_mono hRange

/-- The proper arc pays for both trips from the original boundary to an
escaping point. Its two boundary endpoints contribute zero to its
Hausdorff length, so the estimate holds for the literal interior trace. -/
theorem proper_arc_interior_length_ge_twice_of_collar_exit
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (a : C(I, Space Γ C)) (ha : smoothProperArc Γ C a)
    {w : ℝ} (hw : 0 ≤ w)
    (hExit : ∃ t : I, w ≤ dist (a 0) (a t) ∧ w ≤ dist (a t) (a 1)) :
    ENNReal.ofReal (2 * w) ≤
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        (range a ∩ relativeInterior Γ C) := by
  obtain ⟨t, hleft, hright⟩ := hExit
  let ν : Measure (Space Γ C) := Measure.hausdorffMeasure 1
  have _ : NullSingletonClass ν :=
    Measure.nullSingletonClass_hausdorff (Space Γ C) (by norm_num)
  have hCover : range a ⊆ (range a ∩ relativeInterior Γ C) ∪ ({a 0} ∪ {a 1}) := by
    rintro _ ⟨s, rfl⟩
    by_cases hs₀ : s = 0
    · subst s
      exact Or.inr (Or.inl (mem_singleton (a 0)))
    by_cases hs₁ : s = 1
    · subst s
      exact Or.inr (Or.inr (mem_singleton (a 1)))
    have h₀ : (0 : I) < s := lt_of_le_of_ne s.property.1 (Ne.symm hs₀)
    have h₁ : s < (1 : I) := lt_of_le_of_ne s.property.2 hs₁
    exact Or.inl ⟨mem_range_self s, ha.2.2.2.1 s ⟨h₀, h₁⟩⟩
  have hZero : ν ({a 0} ∪ {a 1}) = 0 := by
    apply le_antisymm _ zero_le
    simpa only [measure_singleton, add_zero] using
      (measure_union_le (μ := ν) ({a 0} : Set (Space Γ C)) {a 1})
  refine (arc_hausdorff_length_ge_twice_of_middle_distances a ha.1 hw hleft hright).trans ?_
  change ν (range a) ≤ ν (range a ∩ relativeInterior Γ C)
  calc
    _ ≤ ν ((range a ∩ relativeInterior Γ C) ∪ ({a 0} ∪ {a 1})) := measure_mono hCover
    _ ≤ ν (range a ∩ relativeInterior Γ C) + ν ({a 0} ∪ {a 1}) := measure_union_le _ _
    _ = _ := by rw [hZero, add_zero]

/-- A surviving arc with both endpoints on one waist must leave that
half-collar. Its actual interior Hausdorff length is at least twice
the size of the two contained endpoint balls. -/
theorem essential_proper_arc_interior_length_ge_twice_same_collar
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (a : C(I, Space Γ C)) (ha : smoothProperArc Γ C a)
    {S : Type*} [TopologicalSpace S] (U : Set (Space Γ C)) (e : S × I ≃ₜ U)
    (h₀ : a 0 ∈ U) (h₁ : a 1 ∈ U)
    (hWaist₀ : (e.symm ⟨a 0, h₀⟩).2 = 0) (hWaist₁ : (e.symm ⟨a 1, h₁⟩).2 = 0)
    {w : ℝ} (hw : 0 ≤ w) (hBall₀ : ball (a 0) w ⊆ U) (hBall₁ : ball (a 1) w ⊆ U) :
    let p : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
    (∀ β : Path (a 0) (a 1),
      (∀ t, β t ∈ (fun q : S × I => (e q).val) '' {q | q.2 = 0}) →
      ¬ Nonempty (p.Homotopy β)) →
    ENNReal.ofReal (2 * w) ≤
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        (range a ∩ relativeInterior Γ C) := by
  intro p hEssential
  obtain ⟨t, ht⟩ := essential_path_exits_same_halfCollar U e h₀ h₁ hWaist₀ hWaist₁
    p hEssential
  change a t ∉ U at ht
  apply proper_arc_interior_length_ge_twice_of_collar_exit Γ C a ha hw
  refine ⟨t, ?_, ?_⟩
  · rw [dist_comm]
    exact le_of_not_gt (fun h => ht (hBall₀ h))
  · exact le_of_not_gt (fun h => ht (hBall₁ h))

/-- Two distinct disjoint open collar neighborhoods of the endpoints
force an intermediate point outside their union. -/
theorem proper_arc_interior_length_ge_twice_of_disjoint_collars
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (a : C(I, Space Γ C)) (ha : smoothProperArc Γ C a)
    (U V : Set (Space Γ C)) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (h₀ : a 0 ∈ U) (h₁ : a 1 ∈ V)
    {w : ℝ} (hw : 0 ≤ w) (hBall₀ : ball (a 0) w ⊆ U) (hBall₁ : ball (a 1) w ⊆ V) :
    ENNReal.ofReal (2 * w) ≤
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
        (range a ∩ relativeInterior Γ C) := by
  have hExit : ∃ t : I, a t ∉ U ∪ V := by
    by_contra! hall
    have hSub : range a ⊆ U ∪ V := by
      rintro _ ⟨t, rfl⟩
      exact hall t
    have hInU := (isPreconnected_range a.continuous).subset_left_of_subset_union hU hV hUV
      hSub ⟨a 0, mem_range_self 0, h₀⟩
    exact Set.disjoint_left.mp hUV (hInU (mem_range_self 1)) h₁
  obtain ⟨t, ht⟩ := hExit
  apply proper_arc_interior_length_ge_twice_of_collar_exit Γ C a ha hw
  refine ⟨t, ?_, ?_⟩
  · rw [dist_comm]
    exact le_of_not_gt (fun h => ht (Or.inl (hBall₀ h)))
  · exact le_of_not_gt (fun h => ht (Or.inr (hBall₁ h)))

/-- The critical doubled collar is open. If the two endpoint distances
are attained simultaneously for every smaller width, compactness of the
parameter interval attains them at the critical width as well. -/
theorem arc_has_both_distances_at_collar_width_of_smaller_widths
    {X : Type*} [MetricSpace X] (a : C(I, X)) {w : ℝ} (hw : 0 < w)
    (hexit : ∀ r : ℝ, 0 < r → r < w →
      ∃ t : I, r ≤ dist (a 0) (a t) ∧ r ≤ dist (a t) (a 1)) :
    ∃ t : I, w ≤ dist (a 0) (a t) ∧ w ≤ dist (a t) (a 1) := by
  let f : I → ℝ := fun t => min (dist (a 0) (a t)) (dist (a t) (a 1))
  have hCont : Continuous f :=
    (continuous_const.dist a.continuous).min (a.continuous.dist continuous_const)
  obtain ⟨t, _, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hCont.continuousOn
  have ht : w ≤ f t := by
    by_contra! ht
    have hNonneg : 0 ≤ f t := le_min dist_nonneg dist_nonneg
    let r := (w + f t) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hrw : r < w := by dsimp [r]; linarith
    have htr : f t < r := by dsimp [r]; linarith
    obtain ⟨u, hu₀, hu₁⟩ := hexit r hr0 hrw
    exact (not_le_of_gt htr) ((le_min hu₀ hu₁).trans (hmax (mem_univ u)))
  exact ⟨t, ht.trans (min_le_left _ _), ht.trans (min_le_right _ _)⟩

end WP.Spectral.RelativeGeodesic
