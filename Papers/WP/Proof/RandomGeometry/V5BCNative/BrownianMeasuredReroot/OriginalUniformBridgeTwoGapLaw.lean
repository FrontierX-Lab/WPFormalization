import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalBridgeTwoAnchorRootCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarBridgeTwoBlockGapDensity

/-! The actual ordinary unit bridge height and two minima observed at a uniform split time. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev ν : Measure TwoAnchorRootCoordinates :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)

/-- The two original segment minima both lie below their actual endpoint heights. -/
def ordinaryBridgeTwoGapSupport : Set TwoAnchorRootCoordinates :=
  {q | q.2.1 < min 0 q.1 ∧ q.2.2 < min 0 q.1}

theorem measurableSet_ordinaryBridgeTwoGapSupport :
    MeasurableSet ordinaryBridgeTwoGapSupport :=
  (measurableSet_lt measurable_snd.fst (measurable_const.min measurable_fst)).inter
    (measurableSet_lt measurable_snd.snd (measurable_const.min measurable_fst))

private def gapDens (s : ℝ≥0) (d : ℝ) : ℝ≥0∞ := ENNReal.ofReal (contourGapDensity s d)

private theorem measurable_gapDens_pair :
    Measurable (fun p : ℝ≥0 × ℝ => gapDens p.1 p.2) := by
  unfold gapDens contourGapDensity gaussianPDFReal
  fun_prop

private def firstDistance (q : TwoAnchorRootCoordinates) : ℝ := q.1 - 2 * q.2.1
private def secondDistance (q : TwoAnchorRootCoordinates) : ℝ := q.1 - 2 * q.2.2

private theorem twoGapDistances_pos {q : TwoAnchorRootCoordinates}
    (hq : q ∈ ordinaryBridgeTwoGapSupport) :
    0 < firstDistance q ∧ 0 < secondDistance q := by
  obtain ⟨hu, hv⟩ := hq
  obtain ⟨hu₀, hu₁⟩ := lt_min_iff.mp hu
  obtain ⟨hv₀, hv₁⟩ := lt_min_iff.mp hv
  constructor <;> dsimp [firstDistance, secondDistance] <;> linarith

private def splitDensity (r : ℝ) (q : TwoAnchorRootCoordinates) : ℝ≥0∞ :=
  gapDens r.toNNReal (firstDistance q) * gapDens (1 - r).toNNReal (secondDistance q)

private theorem measurable_splitDensity :
    Measurable (Function.uncurry splitDensity) := by
  have hNN : Measurable Real.toNNReal := continuous_real_toNNReal.measurable
  have hFirst : Measurable (fun q : TwoAnchorRootCoordinates => firstDistance q) := by
    unfold firstDistance
    fun_prop
  have hSecond : Measurable (fun q : TwoAnchorRootCoordinates => secondDistance q) := by
    unfold secondDistance
    fun_prop
  exact (measurable_gapDens_pair.comp
    ((hNN.comp measurable_fst).prodMk (hFirst.comp measurable_snd))).mul
    (measurable_gapDens_pair.comp ((hNN.comp (measurable_const.sub measurable_fst)).prodMk
      (hSecond.comp measurable_snd)))

set_option maxHeartbeats 800000 in
-- Keep the physical duration before simplifying each nested integration binder.
private theorem splitDensity_lintegral {r : ℝ} (hr : r ∈ Ioo 0 1)
    (f : TwoAnchorRootCoordinates → ℝ≥0∞) (hf : Measurable f) :
    let s := r.toNNReal
    let t := (1 - r).toNNReal
    gaussianPDF 0 1 0 *
      (∫⁻ p, f p ∂(ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t)) =
      ∫⁻ p in ordinaryBridgeTwoGapSupport, splitDensity r p * f p ∂ν := by
  intro s t
  have hs : 0 < s := Real.toNNReal_pos.2 hr.1
  have ht : 0 < t := Real.toNNReal_pos.2 (sub_pos.2 hr.2)
  have hTotal : s + t = 1 := by
    apply NNReal.eq
    simp [s, t, Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal _ (sub_nonneg.2 hr.2.le)]
  have hWeight : gaussianPDF 0 (s + t) 0 = gaussianPDF 0 1 0 :=
    congrArg (fun v => gaussianPDF 0 v 0) hTotal
  rw [← hWeight, ordinaryScalarBridgeTwoBlockMinimum_gap_lintegral s t hs ht 0 0 f hf]
  change (∫⁻ z, ∫⁻ u in Iio (min 0 z), ∫⁻ v in Iio (min z 0),
      gapDens s (0 + z - 2 * u) * (gapDens t (z + 0 - 2 * v) * f (z, u, v))) = _
  let G (p : TwoAnchorRootCoordinates) := splitDensity r p * f p
  have hG : Measurable G := (measurable_splitDensity.comp measurable_prodMk_left).mul hf
  let E := ordinaryBridgeTwoGapSupport
  have hE : MeasurableSet E := measurableSet_ordinaryBridgeTwoGapSupport
  have hIG : Measurable (E.indicator G) := hG.indicator hE
  rw [← lintegral_indicator hE, lintegral_prod _ hIG.aemeasurable]
  apply lintegral_congr
  intro z
  have hSection : Measurable (fun p : ℝ × ℝ => E.indicator G (z, p)) :=
    hIG.comp measurable_prodMk_left
  rw [lintegral_prod _ hSection.aemeasurable]
  simp_rw [← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro u
  by_cases hu : u < min 0 z
  · rw [Set.indicator_of_mem (show u ∈ Iio (min 0 z) from hu)]
    apply lintegral_congr
    intro v
    by_cases hv : v < min z 0
    · have hv' : v < min 0 z := by simpa only [min_comm] using hv
      rw [Set.indicator_of_mem (show v ∈ Iio (min z 0) from hv),
        Set.indicator_of_mem (show (z, u, v) ∈ E from ⟨hu, hv'⟩)]
      change gapDens s (0 + z - 2 * u) * (gapDens t (z + 0 - 2 * v) * f (z, u, v)) =
        (gapDens s (z - 2 * u) * gapDens t (z - 2 * v)) * f (z, u, v)
      rw [zero_add, add_zero, mul_assoc]
    · have hv' : ¬v < min 0 z := by simpa only [min_comm] using hv
      rw [Set.indicator_of_notMem (show v ∉ Iio (min z 0) from hv),
        Set.indicator_of_notMem (show (z, u, v) ∉ E from fun h => hv' h.2)]
  · rw [Set.indicator_of_notMem (show u ∉ Iio (min 0 z) from hu)]
    symm
    calc
      _ = ∫⁻ v : ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro v
        exact Set.indicator_of_notMem (show (z, u, v) ∉ E from fun h => hu h.1) _
      _ = _ := lintegral_zero

set_option maxHeartbeats 800000 in
-- The product measure keeps the time and the three signed coordinates in the same integral.
/-- After integrating the original uniform split time, the true ordinary bridge zigzag
has the single total-length gap density, integrated against all signed heights and minima. -/
theorem original_uniformBridgeTwoGap_lintegral (f : TwoAnchorRootCoordinates → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ r in Ioo (0 : ℝ) 1,
      let s := r.toNNReal
      let t := (1 - r).toNNReal
      gaussianPDF 0 1 0 * (∫⁻ p, f p ∂(ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t))) =
      ∫⁻ p in ordinaryBridgeTwoGapSupport,
        contourGapTimeSimplex 1 [firstDistance p, secondDistance p] * f p ∂ν := by
  calc
    _ = ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ p in ordinaryBridgeTwoGapSupport,
        splitDensity r p * f p ∂ν := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact splitDensity_lintegral hr f hf
    _ = ∫⁻ p in ordinaryBridgeTwoGapSupport, ∫⁻ r in Ioo (0 : ℝ) 1,
        splitDensity r p * f p :=
      lintegral_lintegral_swap
        (measurable_splitDensity.mul (hf.comp measurable_snd)).aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_ordinaryBridgeTwoGapSupport
      intro p _
      have hSec : Measurable (fun r => splitDensity r p) :=
        measurable_splitDensity.comp measurable_prodMk_right
      change (∫⁻ r in Ioo (0 : ℝ) 1, splitDensity r p * f p) =
        contourGapTimeSimplex 1 [firstDistance p, secondDistance p] * f p
      rw [lintegral_mul_const _ hSec]
      rfl

/-- Total physical gap length of an excursion zigzag with its two original ordered anchors. -/
def twoAnchorExcursionGapSum (p : TwoAnchorRootCoordinates) : ℝ :=
  p.1 + (p.1 + p.2.1 - 2 * p.2.2) + p.2.1

private theorem measurable_twoAnchorExcursionGapSum : Measurable twoAnchorExcursionGapSum := by
  unfold twoAnchorExcursionGapSum
  fun_prop

private theorem branchDensity_lintegral
    (rotate : TwoAnchorRootCoordinates → TwoAnchorRootCoordinates)
    (hRotate : MeasurePreserving rotate ν ν)
    (S : Set TwoAnchorRootCoordinates) (hS : S ⊆ ordinaryBridgeTwoGapSupport)
    (hPre : rotate ⁻¹' twoAnchorExcursionGapSupport = S)
    (hSum : ∀ p, twoAnchorExcursionGapSum (rotate p) = firstDistance p + secondDistance p)
    (f : TwoAnchorRootCoordinates → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p in ordinaryBridgeTwoGapSupport,
      contourGapTimeSimplex 1 [firstDistance p, secondDistance p] *
        S.indicator (f ∘ rotate) p ∂ν) =
      ∫⁻ p in twoAnchorExcursionGapSupport,
        2 * gapDens 1 (twoAnchorExcursionGapSum p) * f p ∂ν := by
  have hSM : MeasurableSet S := hPre ▸
    measurableSet_twoAnchorExcursionGapSupport.preimage hRotate.measurable
  let F (p : TwoAnchorRootCoordinates) := 2 * gapDens 1 (twoAnchorExcursionGapSum p) * f p
  have hF : Measurable F :=
    (measurable_const.mul (measurable_gapDens_pair.comp
      (measurable_const.prodMk measurable_twoAnchorExcursionGapSum))).mul hf
  have hShift := hRotate.setLIntegral_comp_preimage measurableSet_twoAnchorExcursionGapSupport hF
  rw [hPre] at hShift
  refine Eq.trans ?_ hShift
  calc
    _ = ∫⁻ p in ordinaryBridgeTwoGapSupport, S.indicator (F ∘ rotate) p ∂ν := by
      apply setLIntegral_congr_fun measurableSet_ordinaryBridgeTwoGapSupport
      intro p hp
      change contourGapTimeSimplex 1 [firstDistance p, secondDistance p] *
        S.indicator (f ∘ rotate) p = S.indicator (F ∘ rotate) p
      by_cases hSP : p ∈ S
      · rw [Set.indicator_of_mem hSP, Set.indicator_of_mem hSP]
        obtain ⟨hFirst, hSecond⟩ := twoGapDistances_pos hp
        rw [contourGapTimeSimplex_eq 1 zero_lt_one _ (by simp) (by
          intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hFirst
          · exact hSecond)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, pow_one,
          List.sum_cons, List.sum_nil, add_zero, Real.toNNReal_one, Function.comp_apply]
        change 2 * gapDens 1 (firstDistance p + secondDistance p) * f (rotate p) =
          2 * gapDens 1 (twoAnchorExcursionGapSum (rotate p)) * f (rotate p)
        rw [hSum]
      · rw [Set.indicator_of_notMem hSP, Set.indicator_of_notMem hSP, mul_zero]
    _ = _ := by
      rw [lintegral_indicator hSM, Measure.restrict_restrict hSM, inter_eq_left.mpr hS]
      rfl

/-- For the two genuine lower-minimum branches of the signed uniform-time bridge, the
weighted rotated zigzag equals the integrated three-gap density of the positive excursion. -/
theorem original_uniformBridgeTwoGap_rotate_lintegral
    (f : TwoAnchorRootCoordinates → ℝ≥0∞) (hf : Measurable f) :
    let g (p : TwoAnchorRootCoordinates) :=
      twoAnchorFirstGapSupport.indicator (f ∘ twoAnchorRotateFirst) p +
        twoAnchorSecondGapSupport.indicator (f ∘ twoAnchorRotateSecond) p
    (∫⁻ r in Ioo (0 : ℝ) 1,
      let s := r.toNNReal
      let t := (1 - r).toNNReal
      gaussianPDF 0 1 0 * (∫⁻ p, g p ∂(ordinaryScalarBridgeMeasure (s + t) 0 0).map
        (ordinaryScalarBridgeTwoBlockMinimum s t))) =
      ∫⁻ p in twoAnchorExcursionGapSupport, (4 : ℝ≥0∞) *
        gapDens 1 (twoAnchorExcursionGapSum p) * f p ∂ν := by
  intro g
  have hA := measurePreserving_twoAnchorRotateFirst
  have hB := measurePreserving_twoAnchorRotateSecond
  have hAS : MeasurableSet twoAnchorFirstGapSupport := twoAnchorRotateFirst_preimage ▸
    measurableSet_twoAnchorExcursionGapSupport.preimage hA.measurable
  have hBS : MeasurableSet twoAnchorSecondGapSupport := twoAnchorRotateSecond_preimage ▸
    measurableSet_twoAnchorExcursionGapSupport.preimage hB.measurable
  let fA := twoAnchorFirstGapSupport.indicator (f ∘ twoAnchorRotateFirst)
  let fB := twoAnchorSecondGapSupport.indicator (f ∘ twoAnchorRotateSecond)
  have hfA : Measurable fA := (hf.comp hA.measurable).indicator hAS
  have hfB : Measurable fB := (hf.comp hB.measurable).indicator hBS
  have hg : Measurable g := hfA.add hfB
  rw [original_uniformBridgeTwoGap_lintegral g hg]
  let K (p : TwoAnchorRootCoordinates) :=
    contourGapTimeSimplex (1 : ℝ) [firstDistance p, secondDistance p]
  have hK : Measurable K := by
    change Measurable (fun p : TwoAnchorRootCoordinates =>
      ∫⁻ r in Ioo (0 : ℝ) 1, splitDensity r p)
    exact (measurable_splitDensity.comp measurable_swap).lintegral_prod_right'
  change (∫⁻ p in ordinaryBridgeTwoGapSupport, K p * (fA p + fB p) ∂ν) = _
  simp_rw [mul_add]
  have hFA : Measurable (fun p => K p * fA p) := hK.mul hfA
  have hFB : Measurable (fun p => K p * fB p) := hK.mul hfB
  rw [lintegral_add_left hFA]
  have hSubA : twoAnchorFirstGapSupport ⊆ ordinaryBridgeTwoGapSupport := by
    intro p hp
    exact ⟨hp.1.trans hp.2, hp.2⟩
  have hSubB : twoAnchorSecondGapSupport ⊆ ordinaryBridgeTwoGapSupport := by
    intro p hp
    exact ⟨hp.2, hp.1.trans hp.2⟩
  have hSumA (p : TwoAnchorRootCoordinates) :
      twoAnchorExcursionGapSum (twoAnchorRotateFirst p) = firstDistance p + secondDistance p :=
    (twoAnchor_gapSum_preserved p).1
  have hSumB (p : TwoAnchorRootCoordinates) :
      twoAnchorExcursionGapSum (twoAnchorRotateSecond p) = firstDistance p + secondDistance p :=
    (twoAnchor_gapSum_preserved p).2
  have hLeft := branchDensity_lintegral _ hA _ hSubA twoAnchorRotateFirst_preimage hSumA f hf
  have hRight := branchDensity_lintegral _ hB _ hSubB twoAnchorRotateSecond_preimage hSumB f hf
  change (∫⁻ p in ordinaryBridgeTwoGapSupport, K p * fA p ∂ν) +
      (∫⁻ p in ordinaryBridgeTwoGapSupport, K p * fB p ∂ν) = _
  rw [hLeft, hRight]
  let F (p : TwoAnchorRootCoordinates) := 2 * gapDens 1 (twoAnchorExcursionGapSum p) * f p
  have hF : Measurable F :=
    (measurable_const.mul (measurable_gapDens_pair.comp
      (measurable_const.prodMk measurable_twoAnchorExcursionGapSum))).mul hf
  change (∫⁻ p in twoAnchorExcursionGapSupport, F p ∂ν) +
    (∫⁻ p in twoAnchorExcursionGapSupport, F p ∂ν) = _
  rw [← lintegral_add_left hF]
  apply setLIntegral_congr_fun measurableSet_twoAnchorExcursionGapSupport
  intro p _
  change (2 * gapDens 1 (twoAnchorExcursionGapSum p) * f p) +
    (2 * gapDens 1 (twoAnchorExcursionGapSum p) * f p) =
    4 * gapDens 1 (twoAnchorExcursionGapSum p) * f p
  rw [← add_mul, ← add_mul]
  norm_num

end WP.V5.Brownian.MeasuredReroot
