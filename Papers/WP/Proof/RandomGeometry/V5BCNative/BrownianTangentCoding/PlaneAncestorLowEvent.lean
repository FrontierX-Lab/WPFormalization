import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneAncestorReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WienerAncestorLowWindows

/-! The common low-ancestor event in CLG (9) has arbitrarily high
probability under the original conditional label law. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private def rationalLowWindow (u v : ℝ≥0) (c : ℝ) : Set (ℝ≥0 → ℝ) :=
  {f | ∃ q : ℚ, (q : ℝ).toNNReal ∈ Ioo u v ∧ f (q : ℝ).toNNReal < -c}

private theorem measurableSet_rationalLowWindow (u v : ℝ≥0) (c : ℝ) :
    MeasurableSet (rationalLowWindow u v c) := by
  unfold rationalLowWindow
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  by_cases h : (q : ℝ).toNNReal ∈ Ioo u v
  · simpa only [h, true_and] using (measurableSet_lt (measurable_pi_apply (q : ℝ).toNNReal)
      (measurable_const (a := -c)))
  · simp [h]

private theorem wiener_lowWindow_iff_rational (B : C(ℝ≥0, ℝ)) {u v : ℝ≥0} (huv : u < v) (c : ℝ) :
    (∃ t ∈ Icc u v, B t < -c) ↔ (B : ℝ≥0 → ℝ) ∈ rationalLowWindow u v c := by
  constructor
  · rintro ⟨t, ht, htB⟩
    let L : Set ℝ := {s | B s.toNNReal < -c}
    have hOpen : IsOpen L := isOpen_lt (B.continuous.comp continuous_real_toNNReal) continuous_const
    have htL : (t : ℝ) ∈ L := by
      change B (t : ℝ).toNNReal < -c
      have htCast : (t : ℝ).toNNReal = t := Subtype.ext (Real.coe_toNNReal _ t.property)
      rwa [htCast]
    have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv
    have htC : (t : ℝ) ∈ closure (Ioo (u : ℝ) (v : ℝ)) := by
      rw [closure_Ioo huvR.ne]
      exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    have hJ : (L ∩ Ioo (u : ℝ) (v : ℝ)).Nonempty :=
      mem_closure_iff_nhds.mp htC L (hOpen.mem_nhds htL)
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).exists_mem_open
      (hOpen.inter isOpen_Ioo) hJ
    have hq₀ : 0 ≤ (q : ℝ) := u.property.trans hq.2.1.le
    have hqI : (q : ℝ).toNNReal ∈ Ioo u v := by
      change (u : ℝ) < ((q : ℝ).toNNReal : ℝ) ∧ ((q : ℝ).toNNReal : ℝ) < (v : ℝ)
      rw [Real.coe_toNNReal _ hq₀]
      exact hq.2
    exact ⟨q, hqI, hq.1⟩
  · rintro ⟨q, hq, hLow⟩
    exact ⟨(q : ℝ).toNNReal, ⟨hq.1.le, hq.2.le⟩, hLow⟩

private def rationalThreeLowWindows (A : ℝ≥0) (c : ℝ) : Set (ℝ≥0 → ℝ) :=
  rationalLowWindow 0 A c ∩ rationalLowWindow A (A ^ 2) c ∩ rationalLowWindow (A ^ 2) (A ^ 4) c

private theorem measurableSet_rationalThreeLowWindows (A : ℝ≥0) (c : ℝ) :
    MeasurableSet (rationalThreeLowWindows A c) :=
  ((measurableSet_rationalLowWindow _ _ _).inter (measurableSet_rationalLowWindow _ _ _)).inter
    (measurableSet_rationalLowWindow _ _ _)

private def planeAncestorLabels (p : PlaneSnakeTransientLifetime × C(ℝ, ℝ)) (h : ℝ≥0) : ℝ :=
  p.2 (planeAncestorRight p.1.val.val h)

private theorem measurable_planeAncestorLabels : Measurable planeAncestorLabels :=
  measurable_pi_iff.mpr measurable_planeAncestorLabel

/-- The single measurable event of the three low windows at the real
plane last-exit times, with rational interior witnesses. -/
def planeThreeLowAncestorEvent (A : ℝ≥0) (c : ℝ) : Set (PlaneSnakeTransientLifetime × C(ℝ, ℝ)) :=
  planeAncestorLabels ⁻¹' rationalThreeLowWindows A c

theorem measurableSet_planeThreeLowAncestorEvent (A : ℝ≥0) (c : ℝ) :
    MeasurableSet (planeThreeLowAncestorEvent A c) :=
  measurable_planeAncestorLabels (measurableSet_rationalThreeLowWindows A c)

theorem planeThreeLowAncestorEvent_lows {A : ℝ≥0} {c : ℝ}
    {p : PlaneSnakeTransientLifetime × C(ℝ, ℝ)} (hp : p ∈ planeThreeLowAncestorEvent A c) :
    (∃ x ∈ Icc 0 (A : ℝ), p.2 (planeAncestorRight p.1.val.val x) < -c) ∧
      (∃ x ∈ Icc (A : ℝ) ((A : ℝ) ^ 2), p.2 (planeAncestorRight p.1.val.val x) < -c) ∧
      ∃ x ∈ Icc ((A : ℝ) ^ 2) ((A : ℝ) ^ 4), p.2 (planeAncestorRight p.1.val.val x) < -c := by
  obtain ⟨⟨⟨q₁, hq₁, hLow₁⟩, ⟨q₂, hq₂, hLow₂⟩⟩, ⟨q₃, hq₃, hLow₃⟩⟩ := hp
  refine ⟨⟨(q₁ : ℝ).toNNReal, ⟨by positivity, ?_⟩, hLow₁⟩,
    ⟨(q₂ : ℝ).toNNReal, ⟨?_, ?_⟩, hLow₂⟩, ⟨(q₃ : ℝ).toNNReal, ⟨?_, ?_⟩, hLow₃⟩⟩
  · exact_mod_cast hq₁.2.le
  · exact_mod_cast hq₂.1.le
  · exact_mod_cast hq₂.2.le
  · exact_mod_cast hq₃.1.le
  · exact_mod_cast hq₃.2.le

private theorem planeThreeLowAncestorEvent_conditionalMeasure (X : PlaneSnakeTransientLifetime)
    {A : ℝ≥0} (hA : 1 < A) (c : ℝ) :
    planeSnakeLabelKernel X.val {Z | (X, Z) ∈ planeThreeLowAncestorEvent A c} =
      standardWienerPathLaw.toMeasure {B | (∃ t ∈ Icc 0 A, B t < -c) ∧
        (∃ t ∈ Icc A (A ^ 2), B t < -c) ∧ (∃ t ∈ Icc (A ^ 2) (A ^ 4), B t < -c)} := by
  let f (Z : C(ℝ, ℝ)) (h : ℝ≥0) : ℝ := Z (planeAncestorRight X.val.val h)
  let g (B : C(ℝ≥0, ℝ)) (h : ℝ≥0) : ℝ := B h
  have hf : Measurable f := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have hg : Measurable g := measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _
  have hPow : A < A ^ 2 := by
    calc
      A = A * 1 := (mul_one A).symm
      _ < A * A := by gcongr
      _ = A ^ 2 := (pow_two A).symm
  have hPow₂ : A ^ 2 < A ^ 4 := by
    calc
      A ^ 2 = A ^ 2 * 1 := (mul_one _).symm
      _ < A ^ 2 * A ^ 2 := by gcongr; exact hA.trans hPow
      _ = A ^ 4 := by ring
  have hWienerEvent : g ⁻¹' rationalThreeLowWindows A c =
      {B | (∃ t ∈ Icc 0 A, B t < -c) ∧ (∃ t ∈ Icc A (A ^ 2), B t < -c) ∧
        (∃ t ∈ Icc (A ^ 2) (A ^ 4), B t < -c)} := by
    ext B
    change ((B : ℝ≥0 → ℝ) ∈ rationalLowWindow 0 A c ∧ (B : ℝ≥0 → ℝ) ∈ rationalLowWindow A (A ^ 2) c) ∧
      (B : ℝ≥0 → ℝ) ∈ rationalLowWindow (A ^ 2) (A ^ 4) c ↔ _
    rw [← wiener_lowWindow_iff_rational B (zero_lt_one.trans hA), ← wiener_lowWindow_iff_rational B hPow,
      ← wiener_lowWindow_iff_rational B hPow₂, and_assoc]
    rfl
  let U := rationalThreeLowWindows A c
  have hU : MeasurableSet U := measurableSet_rationalThreeLowWindows A c
  change planeSnakeLabelKernel X.val (f ⁻¹' U) = _
  rw [← Measure.map_apply hf hU, planeAncestorLabels_coordinateLaw X.val X.property.1 X.property.2,
    Measure.map_apply hg hU, hWienerEvent]

/-- At the actual plane marginal, the three strict low labels of (9)
hold on a single Borel event of arbitrarily high probability. The choice
of the three heights is uniform over the transient lifetime law. -/
theorem planeThreeLowAncestorEvent_high_probability (c δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ A : ℝ≥0, 1 < A ∧ ∀ ν : ProbabilityMeasure PlaneSnakeTransientLifetime,
      let K := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
      1 - δ < (ν.toMeasure ⊗ₘ K).real (planeThreeLowAncestorEvent A c) := by
  obtain ⟨A, hA, hW⟩ := wiener_three_low_ancestor_windows c δ hδ hδ'
  refine ⟨A, hA, fun ν => ?_⟩
  let K : Kernel PlaneSnakeTransientLifetime C(ℝ, ℝ) := planeSnakeLabelKernel.comap Subtype.val measurable_subtype_coe
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ measurable_subtype_coe
  let E := planeThreeLowAncestorEvent A c
  let W : Set C(ℝ≥0, ℝ) := {B | (∃ t ∈ Icc 0 A, B t < -c) ∧
    (∃ t ∈ Icc A (A ^ 2), B t < -c) ∧ (∃ t ∈ Icc (A ^ 2) (A ^ 4), B t < -c)}
  have hE : MeasurableSet E := measurableSet_planeThreeLowAncestorEvent A c
  have hLaw : (ν.toMeasure ⊗ₘ K) E = standardWienerPathLaw.toMeasure W := by
    rw [Measure.compProd_apply hE]
    calc
      _ = ∫⁻ _ : PlaneSnakeTransientLifetime, standardWienerPathLaw.toMeasure W ∂ν.toMeasure := by
        apply lintegral_congr
        intro X
        exact planeThreeLowAncestorEvent_conditionalMeasure X hA c
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  change 1 - δ < ((ν.toMeasure ⊗ₘ K) E).toReal
  rw [hLaw]
  exact hW

/-- For each transient lifetime the actual ancestor labels cross any
fixed negative level at a finite ancestor height almost surely. -/
theorem planeAncestorLabels_ae_hit_low (X : PlaneSnakeTransientLifetime) (c : ℝ) :
    ∀ᵐ Z : C(ℝ, ℝ) ∂planeSnakeLabelKernel X.val,
      ∃ x : ℝ, 0 ≤ x ∧ Z (planeAncestorRight X.val.val x) < -c := by
  let μ := planeSnakeLabelKernel X.val
  let G : Set C(ℝ, ℝ) := ⋃ q : ℚ, {Z | Z (planeAncestorRight X.val.val (q : ℝ).toNNReal) < -c}
  have hG : MeasurableSet G := MeasurableSet.iUnion fun _ =>
    measurableSet_lt (ContinuousMap.measurable_eval _) measurable_const
  have hLower (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) : 1 - δ < μ.real G := by
    obtain ⟨A, hA, hW⟩ := wiener_three_low_ancestor_windows c δ hδ hδ'
    let E : Set C(ℝ, ℝ) := {Z | (X, Z) ∈ planeThreeLowAncestorEvent A c}
    have hLaw := congrArg ENNReal.toReal (planeThreeLowAncestorEvent_conditionalMeasure X hA c)
    change μ.real E = _ at hLaw
    have hSubset : E ⊆ G := by
      intro Z hZ
      obtain ⟨⟨⟨q, _, hq⟩, _⟩, _⟩ := hZ
      exact mem_iUnion.mpr ⟨q, hq⟩
    exact (hW.trans_eq hLaw.symm).trans_le (measureReal_mono hSubset)
  have hOne : 1 ≤ μ.real G := by
    by_contra! h
    let δ := (1 - μ.real G) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [h]
    have hδ' : δ ≤ 1 := by dsimp [δ]; linarith only [measureReal_nonneg (μ := μ) (s := G)]
    have hBound := hLower δ hδ hδ'
    dsimp [δ] at hBound
    linarith only [h, hBound]
  have hNullReal : μ.real Gᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hG]
    have hNonneg : 0 ≤ μ.real Gᶜ := measureReal_nonneg
    rw [probReal_compl_eq_one_sub hG] at hNonneg
    linarith only [hNonneg, hOne]
  have hAE : ∀ᵐ Z ∂μ, Z ∈ G := ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hNullReal)
  filter_upwards [hAE] with Z hZ
  obtain ⟨q, hq⟩ := mem_iUnion.mp hZ
  exact ⟨(q : ℝ).toNNReal, (q : ℝ).toNNReal.property, hq⟩

end WP.V5.Brownian.TangentCoding
