import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheeger

/-! Coarea upper bound for the intrinsic relaxed perimeter. Clipped ramps
localize the slope to shrinking level windows, and their L¹ limits are the
indicators used in the perimeter definition. -/

noncomputable section

open Set
open scoped ENNReal NNReal

namespace WP.Spectral.RelativeGeodesic

open WP.Analysis.MetricRelaxation

/-- Affine interpolation from zero to one across the interval [t, t + ε]. -/
def clippedRamp (t ε s : ℝ) : ℝ := min (max ((s - t) / ε) 0) 1

theorem clippedRamp_eq_zero {t ε s : ℝ} (hε : 0 < ε) (hs : s ≤ t) :
    clippedRamp t ε s = 0 := by
  rw [clippedRamp, max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hε.le)]
  norm_num

theorem clippedRamp_eq_one {t ε s : ℝ} (hε : 0 < ε) (hs : t + ε ≤ s) :
    clippedRamp t ε s = 1 := by
  have h : 1 ≤ (s - t) / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [clippedRamp, min_eq_right (h.trans (le_max_left _ _))]

theorem lipschitzWith_clippedRamp (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (clippedRamp t ε) := by
  have hlin : LipschitzWith (Real.toNNReal ε⁻¹) (fun s : ℝ => (s - t) / ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((x - t) / ε) ((y - t) / ε) ≤ _
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hε,
      Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), div_eq_mul_inv]
    exact le_of_eq (mul_comm _ _)
  exact (hlin.max_const 0).min_const 1

variable {X : Type*} [MetricSpace X]

private theorem localSlope_comp_lipschitz_le (f : X → ℝ) {g : ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x : X) :
    localSlope (g ∘ f) x ≤ (K : ℝ≥0∞) * localSlope f x := by
  let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  unfold localSlope
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun r => (iInf_le _ r).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y => ?_
  apply le_trans _ (le_iSup (fun z : {z : X // z ≠ x ∧ dist z x < r.val} =>
    (K : ℝ≥0∞) * ENNReal.ofReal (|f z.val - f x| / dist z.val x)) y)
  change ENNReal.ofReal (|g (f y.val) - g (f x)| / dist y.val x) ≤ _
  have hy := hg.dist_le_mul (f y.val) (f x)
  rw [Real.dist_eq, Real.dist_eq] at hy
  calc
    _ ≤ ENNReal.ofReal (((K : ℝ) * |f y.val - f x|) / dist y.val x) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hy dist_nonneg)
    _ = _ := by rw [mul_div_assoc, ENNReal.ofReal_mul K.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]

private theorem localSlope_eq_zero_on_ball (f : X → ℝ) (x : X)
    {r : ℝ} (hr : 0 < r) (hball : ∀ y, dist y x < r → f y = f x) :
    localSlope f x = 0 := by
  unfold localSlope
  apply le_antisymm _ zero_le
  refine (iInf_le _ ⟨r, hr⟩).trans (iSup_le fun y => ?_)
  rw [hball y.val y.property.2]
  simp

/-- The local slope of a clipped level-set approximation vanishes off its transition
interval, and on the transition interval it is at most ε⁻¹ times the source slope. -/
theorem localSlope_clippedRamp_le (f : X → ℝ) (hf : Continuous f)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) (x : X) :
    localSlope (clippedRamp t ε ∘ f) x ≤
      if f x ∈ Icc t (t + ε) then (ENNReal.ofReal ε⁻¹) * localSlope f x else 0 := by
  split_ifs with hx
  · exact localSlope_comp_lipschitz_le f (lipschitzWith_clippedRamp t hε) x
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hbelow | habove
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt hf continuous_const) x hbelow
      refine (localSlope_eq_zero_on_ball _ x hr ?_).le
      intro y hy
      have hfy : f y < t := hball hy
      exact (clippedRamp_eq_zero hε hfy.le).trans (clippedRamp_eq_zero hε hbelow.le).symm
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt continuous_const hf) x habove
      refine (localSlope_eq_zero_on_ball _ x hr ?_).le
      intro y hy
      have hfy : t + ε < f y := hball hy
      exact (clippedRamp_eq_one hε hfy.le).trans (clippedRamp_eq_one hε habove.le).symm

end WP.Spectral.RelativeGeodesic


namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory
open scoped _root_.Topology
open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger

variable {X : Type*} [MeasurableSpace X]

private theorem clippedRamp_mem (t ε s : ℝ) : clippedRamp t ε s ∈ Icc 0 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private def rampWidth (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem rampWidth_pos (n : ℕ) : 0 < rampWidth n := by
  unfold rampWidth
  positivity

private theorem eventually_rampWidth_lt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, rampWidth n < a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [rampWidth, ← one_div, one_div_lt hpos ha]
  linarith only [hN, hcast]

private def levelDensity (f : X → ℝ) (g : X → ℝ≥0∞) (ε t : ℝ) (x : X) : ℝ≥0∞ :=
  if f x ∈ Icc t (t + ε) then ENNReal.ofReal ε⁻¹ * g x else 0

private theorem levelDensity_measurable {f : X → ℝ} (hf : Measurable f)
    {g : X → ℝ≥0∞} (hg : Measurable g) (ε : ℝ) :
    Measurable (Function.uncurry (levelDensity f g ε)) := by
  apply Measurable.ite _ (measurable_const.mul (hg.comp measurable_snd)) measurable_const
  exact (measurableSet_le measurable_fst (hf.comp measurable_snd)).inter
    (measurableSet_le (hf.comp measurable_snd) (measurable_fst.add measurable_const))

private theorem lintegral_levelDensity_le (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {g : X → ℝ≥0∞} (hg : Measurable g)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, levelDensity f g ε t x ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  rw [lintegral_lintegral_swap (levelDensity_measurable hf hg ε).aemeasurable]
  apply lintegral_mono
  intro x
  have hwindow : (fun t => levelDensity f g ε t x) =
      (Icc (f x - ε) (f x)).indicator (fun _ => ENNReal.ofReal ε⁻¹ * g x) := by
    funext t
    have heq : f x ∈ Icc t (t + ε) ↔ t ∈ Icc (f x - ε) (f x) := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith only [ha, hb]
    simp only [levelDensity, heq, indicator_apply]
  change (∫⁻ t in Ioi (0 : ℝ), levelDensity f g ε t x) ≤ g x
  rw [hwindow, lintegral_indicator measurableSet_Icc, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Icc]
  have hvol : volume (Icc (f x - ε) (f x) ∩ Ioi 0) ≤ ENNReal.ofReal ε := by
    calc
      _ ≤ volume (Icc (f x - ε) (f x)) := measure_mono inter_subset_left
      _ = _ := by rw [Real.volume_Icc, sub_sub_cancel]
  calc
    _ ≤ (ENNReal.ofReal ε⁻¹ * g x) * ENNReal.ofReal ε :=
      mul_le_mul_of_nonneg_left hvol zero_le
    _ = g x := by
      rw [ENNReal.ofReal_inv_of_pos hε, mul_right_comm, ENNReal.inv_mul_cancel
        (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top, one_mul]

variable [MetricSpace X]

private theorem perimeter_le_liminf_of_bounded_sequence (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (sequence : ℕ → CompactLipschitzL1 μ)
    (hMeas : ∀ n, Measurable (sequence n).val)
    (hBounds : ∀ n x, (sequence n).val x ∈ Icc 0 (1 : ℝ))
    (hPoint : ∀ x, ∀ᶠ n in atTop, (sequence n).val x = A.indicator (fun _ => 1) x) :
    perimeter μ A hA (measure_ne_top μ A) ≤
      liminf (fun n => compactLipschitzVariation μ (sequence n)) atTop := by
  let limit : X → ℝ := A.indicator (fun _ => 1)
  have hmLimit : Measurable limit := measurable_const.indicator hA
  have hLpLimit : MemLp limit 1 μ := (memLp_const (1 : ℝ)).indicator hA
  let ramp (n : ℕ) := (sequence n).val
  have hmRamp (n : ℕ) : Measurable (ramp n) := hMeas n
  have hEventually x : ∀ᶠ n in atTop, ramp n x = limit x := hPoint x
  have hLpRamp (n : ℕ) : MemLp (ramp n) 1 μ := (sequence n).property.2.2
  have hLimitToLp : hLpLimit.toLp limit = indicatorConstLp 1 hA (measure_ne_top μ A) 1 := by
    apply Lp.ext
    exact hLpLimit.coeFn_toLp.trans indicatorConstLp_coeFn.symm
  have hLimitBounds x : limit x ∈ Icc 0 1 := by
    by_cases hx : x ∈ A <;> simp [limit, hx]
  have hDCT : Tendsto (fun n => ∫⁻ x, ‖ramp n x - limit x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hmeas n : Measurable (fun x => ‖ramp n x - limit x‖ₑ) := by
      simp_rw [Real.enorm_eq_ofReal_abs]
      exact (continuous_abs.measurable.comp ((hmRamp n).sub hmLimit)).ennreal_ofReal
    have hbound n x : ‖ramp n x - limit x‖ₑ ≤ (1 : ℝ≥0∞) := by
      have hr := hBounds n x
      have hl := hLimitBounds x
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hr.1, hl.2],
        by linarith [hr.2, hl.1]⟩)
    have hpoint x : Tendsto (fun n => ‖ramp n x - limit x‖ₑ) atTop (𝓝 0) := by
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hEventually x] with n hn
      simp [hn]
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (μ := μ) (f := fun _ => 0) (fun _ => 1) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun n => Eventually.of_forall (hbound n))
      (by simp) (Eventually.of_forall hpoint)
  have hLpConv : Tendsto (fun n => (sequence n).toL1) atTop (𝓝 (hLpLimit.toLp limit)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' ramp hLpRamp limit hLpLimit).mpr
    have hmeas n : AEStronglyMeasurable (ramp n - limit) μ :=
      (hmRamp n).aestronglyMeasurable.sub hmLimit.aestronglyMeasurable
    simp_rw [eLpNorm_one_eq_lintegral_enorm (hmeas _), Pi.sub_apply]
    exact hDCT
  rw [hLimitToLp] at hLpConv
  unfold perimeter totalVariation
  exact iInf_le_of_le sequence (iInf_le_of_le hLpConv le_rfl)

private theorem perimeter_level_le_liminf (μ : Measure X) [IsFiniteMeasure μ]
    (f : CompactLipschitzL1 μ) (hf : Measurable f.val) {g : X → ℝ≥0∞}
    (hmajor : ∀ᵐ x ∂μ, localSlope f.val x ≤ g x) {t : ℝ} (ht : 0 < t) :
    perimeter μ {x | t < f.val x} (measurableSet_lt measurable_const hf)
      (measure_ne_top μ _) ≤
      liminf (fun n => ∫⁻ x, levelDensity f.val g (rampWidth n) t x ∂μ) atTop := by
  let A : Set X := {x | t < f.val x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  let ramp (n : ℕ) := clippedRamp t (rampWidth n) ∘ f.val
  have hLipsRamp n := lipschitzWith_clippedRamp t (rampWidth_pos n)
  have hmRamp n : Measurable (ramp n) := (hLipsRamp n).continuous.measurable.comp hf
  have hBounds n x : ramp n x ∈ Icc 0 1 := clippedRamp_mem _ _ _
  have hLpRamp n : MemLp (ramp n) 1 μ := MemLp.of_bound (hmRamp n).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hBounds n x).1]
      exact (hBounds n x).2)
  obtain ⟨K, hK⟩ := f.property.2.1
  let sequence (n : ℕ) : CompactLipschitzL1 μ :=
    ⟨ramp n, f.property.1.comp_left (clippedRamp_eq_zero (rampWidth_pos n) ht.le),
      ⟨_, (hLipsRamp n).comp hK⟩, hLpRamp n⟩
  have hEventually x : ∀ᶠ n in atTop, ramp n x = A.indicator (fun _ => 1) x := by
    by_cases hx : t < f.val x
    · filter_upwards [eventually_rampWidth_lt (sub_pos.mpr hx)] with n hn
      have hle : t + rampWidth n ≤ f.val x := by linarith only [hn]
      change clippedRamp t (rampWidth n) (f.val x) = A.indicator (fun _ => 1) x
      rw [clippedRamp_eq_one (rampWidth_pos n) hle, indicator_of_mem (show x ∈ A from hx)]
    · exact Eventually.of_forall fun n => by
        change clippedRamp t (rampWidth n) (f.val x) = A.indicator (fun _ => 1) x
        rw [clippedRamp_eq_zero (rampWidth_pos n) (le_of_not_gt hx),
          indicator_of_notMem (show x ∉ A from hx)]
  have hVar n : compactLipschitzVariation μ (sequence n) ≤
      ∫⁻ x, levelDensity f.val g (rampWidth n) t x ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hmajor] with x hx
    refine (localSlope_clippedRamp_le f.val hK.continuous t (rampWidth_pos n) x).trans ?_
    unfold levelDensity
    split_ifs <;> simp [mul_le_mul_of_nonneg_left hx zero_le]
  exact (perimeter_le_liminf_of_bounded_sequence μ A hA sequence hmRamp hBounds hEventually).trans
    (Filter.liminf_le_liminf (f := atTop) (Eventually.of_forall hVar))

/-- The intrinsic relaxed perimeter from actual compact Lipschitz L¹-approximation
satisfies the coarea upper bound on positive levels. The measurable upper bound
is on the pointwise metric slope and may be the slope itself when measurable.
This theorem uses relative intrinsic variation, including on a metric space
with boundary. It leaves geometric perimeter identification to a separate step. -/
theorem relaxed_perimeter_coarea_le (μ : Measure X) [IsFiniteMeasure μ]
    (f : CompactLipschitzL1 μ) (hf : Measurable f.val) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hmajor : ∀ᵐ x ∂μ, localSlope f.val x ≤ g x) :
    (∫⁻ t in Ioi (0 : ℝ),
      perimeter μ {x | t < f.val x} (measurableSet_lt measurable_const hf)
        (measure_ne_top μ _)) ≤ ∫⁻ x, g x ∂μ := by
  let bound (n : ℕ) (t : ℝ) := ∫⁻ x, levelDensity f.val g (rampWidth n) t x ∂μ
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => bound n t) atTop := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with t ht
      exact perimeter_level_le_liminf μ f hf hmajor ht
    _ ≤ liminf (fun n => ∫⁻ t in Ioi (0 : ℝ), bound n t) atTop :=
      lintegral_liminf_le fun n =>
        (levelDensity_measurable hf hg (rampWidth n)).lintegral_prod_right
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n =>
      lintegral_levelDensity_le μ hf hg (rampWidth_pos n)))


omit [MetricSpace X] [MeasurableSpace X] in
private theorem bounded_product_diff_le (p q : X → ℝ)
    (hp : ∀ x, p x ∈ Icc 0 1) (hq : ∀ x, q x ∈ Icc 0 1) (x y : X) :
    |p x * q x - p y * q y| ≤ |q x - q y| + |p x - p y| := by
  calc
    _ = |p x * (q x - q y) + (p x - p y) * q y| := by
      congr 1
      ring
    _ ≤ |p x * (q x - q y)| + |(p x - p y) * q y| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hp x).1, abs_of_nonneg (hq y).1]
      exact add_le_add
        (mul_le_of_le_one_left (abs_nonneg _) (hp x).2)
        (mul_le_of_le_one_right (abs_nonneg _) (hq y).2)

omit [MeasurableSpace X] in
private theorem lipschitzWith_bounded_product (p q : X → ℝ) {K L : ℝ≥0}
    (hp : ∀ x, p x ∈ Icc 0 1) (hq : ∀ x, q x ∈ Icc 0 1)
    (hK : LipschitzWith K p) (hL : LipschitzWith L q) :
    LipschitzWith (K + L) (fun x => p x * q x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h₁ := hK.dist_le_mul x y
  have h₂ := hL.dist_le_mul x y
  rw [Real.dist_eq] at h₁ h₂ ⊢
  exact (bounded_product_diff_le p q hp hq x y).trans
    (by simpa only [NNReal.coe_add, add_mul, add_comm] using add_le_add h₂ h₁)

omit [MeasurableSpace X] in
private theorem localSlope_bounded_product_le (p q : X → ℝ) {K : ℝ≥0}
    (hp : ∀ x, p x ∈ Icc 0 1) (hq : ∀ x, q x ∈ Icc 0 1)
    (hK : LipschitzWith K p) (x : X) :
    localSlope (fun y => p y * q y) x ≤ localSlope q x + K := by
  unfold localSlope
  rw [ENNReal.iInf_add]
  refine le_iInf fun r => (iInf_le _ r).trans (iSup_le fun y => ?_)
  have hL := hK.dist_le_mul y.val x
  rw [Real.dist_eq] at hL
  have hd : 0 < dist y.val x := dist_pos.2 y.property.1
  calc
    _ ≤ ENNReal.ofReal ((|q y.val - q x| + |p y.val - p x|) / dist y.val x) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (bounded_product_diff_le p q hp hq y.val x) hd.le)
    _ = ENNReal.ofReal (|q y.val - q x| / dist y.val x) +
        ENNReal.ofReal (|p y.val - p x| / dist y.val x) := by
      rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      refine add_le_add (le_iSup_of_le y le_rfl) ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hd).2 hL)

private def cutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  unfold cutoffRadius
  positivity

private def properCutoff (x₀ : X) (n : ℕ) (x : X) : ℝ :=
  clippedRamp (-(2 * cutoffRadius n)) (cutoffRadius n) (-dist x x₀)

omit [MeasurableSpace X] in
private theorem properCutoff_lipschitz (x₀ : X) (n : ℕ) :
    LipschitzWith (Real.toNNReal (cutoffRadius n)⁻¹) (properCutoff x₀ n) := by
  have hdist : LipschitzWith 1 (fun x : X => -dist x x₀) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, neg_sub_neg, NNReal.coe_one, one_mul]
    rw [abs_le]
    have h₁ := dist_triangle x y x₀
    have h₂ := dist_triangle y x x₀
    rw [dist_comm y x] at h₂
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  change LipschitzWith _ (clippedRamp (-(2 * cutoffRadius n)) (cutoffRadius n) ∘
    fun x : X => -dist x x₀)
  simpa only [mul_one] using
    (lipschitzWith_clippedRamp (-(2 * cutoffRadius n)) (cutoffRadius_pos n)).comp hdist

omit [MeasurableSpace X] in
private theorem properCutoff_compact [ProperSpace X] (x₀ : X) (n : ℕ) :
    HasCompactSupport (properCutoff x₀ n) := by
  apply (isCompact_closedBall x₀ (2 * cutoffRadius n)).of_isClosed_subset
    (isClosed_tsupport (properCutoff x₀ n))
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change dist x x₀ ≤ 2 * cutoffRadius n
  by_contra! h
  exact hx (clippedRamp_eq_zero (cutoffRadius_pos n) (by linarith))

omit [MeasurableSpace X] in
private theorem properCutoff_eventually_eq_one (x₀ x : X) :
    ∀ᶠ n in atTop, properCutoff x₀ n x = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x x₀)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  change clippedRamp (-(2 * cutoffRadius n)) (cutoffRadius n) (-dist x x₀) = 1
  exact clippedRamp_eq_one (t := -(2 * cutoffRadius n)) (s := -dist x x₀)
    (cutoffRadius_pos n) (by unfold cutoffRadius; linarith)

private theorem properCutoff_lipschitz_tendsto_zero :
    Tendsto (fun n => ENNReal.ofReal (cutoffRadius n)⁻¹) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop
    (𝓝 (ENNReal.ofReal 0))
  simpa only [one_div] using
    (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem perimeter_level_le_liminf_proper [ProperSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    (f : X → ℝ) {K : ℝ≥0} (hK : LipschitzWith K f) {g : X → ℝ≥0∞}
    (hmajor : ∀ᵐ x ∂μ, localSlope f x ≤ g x) (t : ℝ) :
    perimeter μ {x | t < f x} (measurableSet_lt measurable_const hK.continuous.measurable)
      (measure_ne_top μ _) ≤
      liminf (fun n => ∫⁻ x, levelDensity f g (rampWidth n) t x ∂μ) atTop := by
  let A : Set X := {x | t < f x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hK.continuous.measurable
  let ramp (n : ℕ) := clippedRamp t (rampWidth n) ∘ f
  let G (n : ℕ) (x : X) := properCutoff x₀ n x * ramp n x
  have hR n x : ramp n x ∈ Icc 0 1 := clippedRamp_mem _ _ _
  have hC n x : properCutoff x₀ n x ∈ Icc 0 1 := clippedRamp_mem _ _ _
  have hG n x : G n x ∈ Icc 0 1 :=
    ⟨mul_nonneg (hC n x).1 (hR n x).1,
      (mul_le_mul_of_nonneg_left (hR n x).2 (hC n x).1).trans (by simpa using (hC n x).2)⟩
  have hLip n := lipschitzWith_bounded_product (properCutoff x₀ n) (ramp n) (hC n) (hR n)
    (properCutoff_lipschitz x₀ n) ((lipschitzWith_clippedRamp t (rampWidth_pos n)).comp hK)
  have hmeas (n : ℕ) : Measurable (G n) := (hLip n).continuous.measurable
  let sequence (n : ℕ) : CompactLipschitzL1 μ :=
    ⟨G n, (properCutoff_compact x₀ n).mul_right, ⟨_, hLip n⟩,
      MemLp.of_bound (hmeas n).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG n x).1]
        exact (hG n x).2)⟩
  have hPoint x : ∀ᶠ n in atTop, G n x = A.indicator (fun _ => 1) x := by
    have hramp : ∀ᶠ n in atTop, ramp n x = A.indicator (fun _ => 1) x := by
      by_cases hx : t < f x
      · filter_upwards [eventually_rampWidth_lt (sub_pos.mpr hx)] with n hn
        change clippedRamp t (rampWidth n) (f x) = _
        rw [clippedRamp_eq_one (rampWidth_pos n) (by linarith only [hn]),
          indicator_of_mem (show x ∈ A from hx)]
      · exact Eventually.of_forall fun n => by
          change clippedRamp t (rampWidth n) (f x) = _
          rw [clippedRamp_eq_zero (rampWidth_pos n) (le_of_not_gt hx),
            indicator_of_notMem (show x ∉ A from hx)]
    filter_upwards [properCutoff_eventually_eq_one x₀ x, hramp] with n hn hn'
    simp [G, hn, hn']
  let E (n : ℕ) := ∫⁻ x, levelDensity f g (rampWidth n) t x ∂μ
  let err (n : ℕ) := ENNReal.ofReal (cutoffRadius n)⁻¹ * μ univ
  have hVar (n : ℕ) : compactLipschitzVariation μ (sequence n) ≤ E n + err n := by
    change (∫⁻ x, localSlope (G n) x ∂μ) ≤ _
    have hl : (∫⁻ x, localSlope (G n) x ∂μ) ≤
        ∫⁻ x, levelDensity f g (rampWidth n) t x +
          ENNReal.ofReal (cutoffRadius n)⁻¹ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hmajor] with x hx
      have hl' := localSlope_bounded_product_le (properCutoff x₀ n) (ramp n)
        (hC n) (hR n) (properCutoff_lipschitz x₀ n) x
      rw [← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (inv_nonneg.mpr (cutoffRadius_pos n).le)] at hl'
      refine hl'.trans (add_le_add ?_ le_rfl)
      refine (localSlope_clippedRamp_le f hK.continuous t (rampWidth_pos n) x).trans ?_
      unfold levelDensity
      split_ifs <;> simp [mul_le_mul_of_nonneg_left hx zero_le]
    rwa [lintegral_add_right _ measurable_const, lintegral_const] at hl
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, zero_mul] using
      ENNReal.Tendsto.mul_const properCutoff_lipschitz_tendsto_zero
        (Or.inr (measure_ne_top μ univ))
  obtain ⟨ns, hlim, hns⟩ := exists_seq_tendsto_liminf (f := atTop) (u := E)
  have hlim' : Tendsto (fun n => E (ns n) + err (ns n)) atTop (𝓝 (liminf E atTop)) := by
    simpa only [Function.comp_apply, add_zero] using hlim.add (herr.comp hns)
  calc
    _ ≤ liminf (fun n => compactLipschitzVariation μ (sequence (ns n))) atTop :=
      perimeter_le_liminf_of_bounded_sequence μ A hA (sequence ∘ ns)
        (fun n => hmeas (ns n)) (fun n => hG (ns n))
        (fun x => hns.eventually (hPoint x))
    _ ≤ liminf (fun n => E (ns n) + err (ns n)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun n => hVar (ns n))
    _ = _ := hlim'.liminf_eq

/-- Relative relaxed coarea for a Lipschitz generator on a proper finite-measure
metric space. Compactly supported approximants are made from the level ramps and
radial cutoffs with slopes tending to zero. In particular, the generator may
be a squared part after subtraction of a nonzero median. -/
theorem relaxed_perimeter_coarea_le_lipschitz [ProperSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X)
    (f : X → ℝ) {K : ℝ≥0} (hK : LipschitzWith K f) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hmajor : ∀ᵐ x ∂μ, localSlope f x ≤ g x) :
    (∫⁻ t in Ioi (0 : ℝ),
      perimeter μ {x | t < f x} (measurableSet_lt measurable_const hK.continuous.measurable)
        (measure_ne_top μ _)) ≤ ∫⁻ x, g x ∂μ := by
  let bound (n : ℕ) (t : ℝ) := ∫⁻ x, levelDensity f g (rampWidth n) t x ∂μ
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun n => bound n t) atTop :=
      lintegral_mono fun t => perimeter_level_le_liminf_proper μ x₀ f hK hmajor t
    _ ≤ liminf (fun n => ∫⁻ t in Ioi (0 : ℝ), bound n t) atTop :=
      lintegral_liminf_le fun n =>
        (levelDensity_measurable hK.continuous.measurable hg (rampWidth n)).lintegral_prod_right
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n =>
      lintegral_levelDensity_le μ hK.continuous.measurable hg (rampWidth_pos n)))

/-- The intrinsic relaxed Cheeger constant bounds the L¹ mass of a nonnegative
test function whose positive support occupies at most half the area. -/
theorem relaxed_cheeger_lintegral_le (μ : Measure X) [IsFiniteMeasure μ]
    (f : CompactLipschitzL1 μ) (hf : Measurable f.val) (hf₀ : ∀ x, 0 ≤ f.val x)
    (hhalf : μ {x | 0 < f.val x} ≤ μ univ / 2) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hmajor : ∀ᵐ x ∂μ, localSlope f.val x ≤ g x)
    {h : ℝ≥0∞} (hh : h ≠ ⊤) (hcheeger : h ≤ cheeger μ) :
    h * (∫⁻ x, ENNReal.ofReal (f.val x) ∂μ) ≤ ∫⁻ x, g x ∂μ := by
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), h * μ {x | t < f.val x} := by
      rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hf₀) hf.aemeasurable,
        lintegral_const_mul' _ _ hh]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ),
          perimeter μ {x | t < f.val x} (measurableSet_lt measurable_const hf)
            (measure_ne_top μ _) := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with t ht
      let A := {x | t < f.val x}
      have hA : MeasurableSet A := measurableSet_lt measurable_const hf
      have hsub : A ⊆ {x | 0 < f.val x} := by
        intro x hx
        exact lt_trans (show 0 < t from ht) (show t < f.val x from hx)
      have hAhalf : μ A ≤ μ univ / 2 := (measure_mono hsub).trans hhalf
      change h * μ A ≤ perimeter μ A hA (measure_ne_top μ A)
      by_cases hA₀ : μ A = 0
      · simp [hA₀]
      by_cases hP : perimeter μ A hA (measure_ne_top μ A) = ⊤
      · rw [hP]
        exact le_top
      let cut : AdmissibleSet μ := ⟨A, hA, bot_lt_iff_ne_bot.mpr hA₀, hAhalf,
        lt_of_le_of_ne le_top hP⟩
      have hratio : h ≤ perimeter μ A hA (measure_ne_top μ A) / μ A :=
        hcheeger.trans (iInf_le _ cut)
      exact ENNReal.mul_le_of_le_div hratio
    _ ≤ _ := relaxed_perimeter_coarea_le μ f hf hg hmajor

end WP.Spectral.RelativeGeodesic
