import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSideAreaLimit

/-! Local rounding and simultaneous length and area budgets for transverse corners. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal Topology

/-- The unit-scale smooth replacement of the graph of absolute value. -/
def roundedUnitCorner (x : ℝ) : ℝ :=
  x * (2 * Real.smoothTransition ((x + 1) / 2) - 1)

/-- The replacement at a positive scale. -/
def roundedCorner (ε x : ℝ) : ℝ := ε * roundedUnitCorner (x / ε)

theorem roundedUnitCorner_contDiff : ContDiff ℝ (⊤ : ℕ∞) roundedUnitCorner := by
  unfold roundedUnitCorner
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + 1) / 2) :=
    (contDiff_id.add contDiff_const).div_const _
  exact contDiff_id.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ha)).sub contDiff_const)

/-- The rounded graph is smooth at the two gluing points and at the
original vertex. -/
theorem roundedCorner_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (roundedCorner ε) :=
  contDiff_const.mul (roundedUnitCorner_contDiff.comp (contDiff_id.div_const ε))

/-- The positive side of the rounded graph is a smooth regular cut in
the whole coordinate plane. Its vertical differential is one. -/
theorem roundedCorner_regular_level (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 - roundedCorner ε p.1) ∧
    ∀ p : ℝ × ℝ,
      fderiv ℝ (fun q : ℝ × ℝ => q.2 - roundedCorner ε q.1) p (0, 1) = 1 := by
  refine ⟨contDiff_snd.sub ((roundedCorner_contDiff ε).comp contDiff_fst), fun p => ?_⟩
  have hg := (roundedCorner_contDiff ε).differentiable (by simp) p.1
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  change fderiv ℝ ((Prod.snd : ℝ × ℝ → ℝ) - roundedCorner ε ∘ Prod.fst) p (0, 1) = 1
  rw [(hsnd.sub (hg.hasFDerivAt.comp p hfst)).fderiv]
  simp

theorem roundedCorner_eq_abs (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : ε ≤ |x|) :
    roundedCorner ε x = |x| := by
  rcases le_or_gt 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx ⊢
    have h : 1 ≤ (x / ε + 1) / 2 := by
      have : 1 ≤ x / ε := (le_div_iff₀ hε).mpr (by simpa using hx)
      linarith
    simp only [roundedCorner, roundedUnitCorner, Real.smoothTransition.one_of_one_le h]
    field_simp
    ring
  · rw [abs_of_neg hn] at hx ⊢
    have h : (x / ε + 1) / 2 ≤ 0 := by
      have : x / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
      linarith
    simp only [roundedCorner, roundedUnitCorner, Real.smoothTransition.zero_of_nonpos h]
    field_simp
    ring

theorem abs_roundedCorner_le_abs (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    |roundedCorner ε x| ≤ |x| := by
  have hχ := abs_le.mpr
    (show -1 ≤ 2 * Real.smoothTransition ((x / ε + 1) / 2) - 1 ∧
      2 * Real.smoothTransition ((x / ε + 1) / 2) - 1 ≤ 1 from
      ⟨by linarith [Real.smoothTransition.nonneg ((x / ε + 1) / 2)],
        by linarith [Real.smoothTransition.le_one ((x / ε + 1) / 2)]⟩)
  rw [roundedCorner, roundedUnitCorner, abs_mul, abs_mul, abs_of_pos hε, abs_div,
    abs_of_pos hε]
  calc
    ε * (|x| / ε * |2 * Real.smoothTransition ((x / ε + 1) / 2) - 1|)
        ≤ ε * (|x| / ε * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hχ (div_nonneg (abs_nonneg _) hε.le)) hε.le
    _ = |x| := by field_simp

/-- The modified smooth arc has length bounded by a fixed constant
times its scale. The two branches outside the modified interval agree
with the original right-angle corner by `roundedCorner_eq_abs`. -/
theorem exists_roundedCorner_hausdorff_length_bound :
    ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      (Measure.hausdorffMeasure 1 : Measure (ℝ × ℝ))
        ((fun x : ℝ => (x, roundedCorner ε x)) '' Icc (-ε) ε) ≤
          ENNReal.ofReal ε * ((C : ℝ≥0∞) * 2) := by
  let F : ℝ → ℝ × ℝ := fun x => (x, roundedUnitCorner x)
  have hF : ContDiff ℝ 1 F :=
    contDiff_id.prodMk (roundedUnitCorner_contDiff.of_le (by simp))
  obtain ⟨C, hC⟩ := hF.contDiffOn.exists_lipschitzOnWith
    (by norm_num : (1 : ℕ∞ω) ≠ 0) (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  refine ⟨C, fun ε hε => ?_⟩
  let f : ℝ → ℝ × ℝ := fun x => (x, roundedCorner ε x)
  let S : ℝ × ℝ → ℝ × ℝ := fun p => ε • p
  have hSet : f '' Icc (-ε) ε = S '' (F '' Icc (-1) 1) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨F (x / ε), ⟨x / ε, ⟨(le_div_iff₀ hε).mpr (by linarith [hx.1]),
        (div_le_iff₀ hε).mpr (by simpa using hx.2)⟩, rfl⟩, ?_⟩
      change (ε * (x / ε), ε * roundedUnitCorner (x / ε)) = (x, roundedCorner ε x)
      exact Prod.ext (by field_simp) rfl
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨ε * x, ⟨?_, ?_⟩, ?_⟩
      · simpa using mul_le_mul_of_nonneg_left hx.1 hε.le
      · simpa using mul_le_mul_of_nonneg_left hx.2 hε.le
      · change (ε * x, ε * roundedUnitCorner (ε * x / ε)) =
          (ε * x, ε * roundedUnitCorner x)
        rw [show ε * x / ε = x by field_simp]
  have hL : LipschitzWith ‖ε‖₊ S := lipschitzWith_smul ε
  have hScale := hL.hausdorffMeasure_image_le (by norm_num : 0 ≤ (1 : ℝ))
    (F '' Icc (-1) 1)
  have hRef := hC.hausdorffMeasure_image_le (by norm_num : 0 ≤ (1 : ℝ))
  rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc] at hRef
  norm_num at hRef
  have hNN : (↑‖ε‖₊ : ℝ≥0∞) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hε]
  change (Measure.hausdorffMeasure 1 : Measure (ℝ × ℝ)) (f '' Icc (-ε) ε) ≤ _
  rw [hSet]
  rw [ENNReal.rpow_one, hNN] at hScale
  exact hScale.trans (by gcongr)

private theorem closure_above_graph {g : ℝ → ℝ} (hg : Continuous g) :
    closure {p : ℝ × ℝ | g p.1 < p.2} = {p | g p.1 ≤ p.2} := by
  have hclosed : IsClosed {p : ℝ × ℝ | g p.1 ≤ p.2} :=
    isClosed_le (hg.comp continuous_fst) continuous_snd
  refine le_antisymm (closure_minimal (fun p hp => (show g p.1 < p.2 from hp).le) hclosed) ?_
  intro p hp
  rw [Metric.mem_closure_iff]
  intro r hr
  have hbase : g p.1 ≤ p.2 := hp
  refine ⟨(p.1, p.2 + r / 2), ?_, ?_⟩
  · change g p.1 < p.2 + r / 2
    linarith
  rw [Prod.dist_eq]
  simp only [dist_self, Real.dist_eq]
  rw [abs_of_nonpos (by linarith : p.2 - (p.2 + r / 2) ≤ 0)]
  exact max_lt (by linarith) (by linarith)

private theorem interior_above_closed_graph {g : ℝ → ℝ} (hg : Continuous g) :
    interior {p : ℝ × ℝ | g p.1 ≤ p.2} = {p | g p.1 < p.2} := by
  have hopen : IsOpen {p : ℝ × ℝ | g p.1 < p.2} :=
    isOpen_lt (hg.comp continuous_fst) continuous_snd
  refine le_antisymm ?_ (interior_maximal (fun p hx => (show g p.1 < p.2 from hx).le) hopen)
  intro p hp
  have hge : g p.1 ≤ p.2 :=
    show p ∈ {p : ℝ × ℝ | g p.1 ≤ p.2} from interior_subset hp
  by_contra hn
  have he : g p.1 = p.2 := hge.antisymm (le_of_not_gt hn)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have htest : (p.1, p.2 - r / 2) ∈ Metric.ball p r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    rw [abs_of_nonpos (by linarith : (p.2 - r / 2) - p.2 ≤ 0)]
    exact max_lt (by linarith) (by linarith)
  have hb : g p.1 ≤ p.2 - r / 2 := hball htest
  linarith

private theorem frontier_above_graph {g : ℝ → ℝ} (hg : Continuous g) :
    frontier {p : ℝ × ℝ | g p.1 < p.2} = range (fun t => (t, g t)) := by
  have hopen : IsOpen {p : ℝ × ℝ | g p.1 < p.2} :=
    isOpen_lt (hg.comp continuous_fst) continuous_snd
  rw [hopen.frontier_eq, closure_above_graph hg]
  ext p
  change (g p.1 ≤ p.2 ∧ ¬ g p.1 < p.2) ↔ ∃ t, (t, g t) = p
  rw [not_lt]
  refine ⟨fun h => ⟨p.1, Prod.ext rfl (h.1.antisymm h.2)⟩, ?_⟩
  rintro ⟨t, rfl⟩
  exact ⟨le_rfl, le_rfl⟩

private def cornerBox (ε : ℝ) : Set (ℝ × ℝ) :=
  Icc (-ε) ε ×ˢ Icc (-ε) ε

private theorem above_rounded_agrees_outside {ε : ℝ} (hε : 0 < ε)
    (p : ℝ × ℝ) (hp : p ∉ cornerBox ε) :
    roundedCorner ε p.1 < p.2 ↔ |p.1| < p.2 := by
  by_cases ha : ε ≤ |p.1|
  · rw [roundedCorner_eq_abs ε hε _ ha]
  have hpa : |p.1| ≤ ε := (lt_of_not_ge ha).le
  have hpb : |roundedCorner ε p.1| ≤ ε :=
    (abs_roundedCorner_le_abs ε hε _).trans hpa
  have hy : ¬ |p.2| ≤ ε := fun h => hp ⟨abs_le.mp hpa, abs_le.mp h⟩
  rw [abs_le, not_and_or, not_le, not_le] at hy
  rcases hy with h | h
  · have hh₁ : ¬ roundedCorner ε p.1 < p.2 :=
      not_lt_of_ge (h.le.trans (abs_le.mp hpb).1)
    have hh₂ : ¬ |p.1| < p.2 :=
      not_lt_of_ge (h.le.trans ((neg_nonpos.mpr hε.le).trans (abs_nonneg _)))
    simp [hh₁, hh₂]
  · simp [(abs_le.mp hpb).2.trans_lt h, hpa.trans_lt h]

/-- Replace one true transverse corner in a chart and localize the newly
inserted frontier and change of side to a small compact rectangle. -/
theorem round_corner_in_open_chart {X : Type*} [MetricSpace X] {D : Set X}
    (hD : IsOpen D) (hReg : interior (closure D) = D)
    (chart : ℝ × ℝ → X) (hc : IsOpenEmbedding chart)
    (hcorner : chart ⁻¹' D = {p | |p.1| < p.2})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set X, IsOpen E ∧ interior (closure E) = E ∧
      chart ⁻¹' E = {p | roundedCorner ε p.1 < p.2} ∧
      (E \ D) ∪ (D \ E) ⊆ chart '' cornerBox ε ∧
      frontier E ⊆ frontier D ∪
        chart '' ((fun t => (t, roundedCorner ε t)) '' Icc (-ε) ε) := by
  let B := chart '' cornerBox ε
  let A : Set (ℝ × ℝ) := {p | roundedCorner ε p.1 < p.2}
  let E := (D \ B) ∪ chart '' A
  have hA : IsOpen A := isOpen_lt
    ((roundedCorner_contDiff ε).continuous.comp continuous_fst) continuous_snd
  have hRegA : interior (closure A) = A := by
    rw [show closure A = {p | roundedCorner ε p.1 ≤ p.2} from
      closure_above_graph (roundedCorner_contDiff ε).continuous]
    exact interior_above_closed_graph (roundedCorner_contDiff ε).continuous
  have hB : IsClosed B :=
    ((isCompact_Icc.prod isCompact_Icc).image hc.continuous).isClosed
  have hE : IsOpen E := (hD.sdiff hB).union (hc.isOpenMap _ hA)
  have hPre : chart ⁻¹' E = A := by
    ext p
    change (chart p ∈ D ∧ chart p ∉ B) ∨ chart p ∈ chart '' A ↔ p ∈ A
    constructor
    · rintro (⟨hpD, hpB⟩ | ⟨q, hq, hqeq⟩)
      · have hx := (above_rounded_agrees_outside hε p
          (fun hp => hpB ⟨p, hp, rfl⟩)).mpr
        apply hx
        change p ∈ chart ⁻¹' D at hpD
        rw [hcorner] at hpD
        exact hpD
      · rwa [← hc.injective hqeq]
    · intro hp
      exact Or.inr ⟨p, hp, rfl⟩
  have hAgree (x : X) (hx : x ∉ B) : x ∈ E ↔ x ∈ D := by
    constructor
    · rintro (⟨hd, _⟩ | ⟨p, hp, rfl⟩)
      · exact hd
      · change p ∈ chart ⁻¹' D
        rw [hcorner]
        exact (above_rounded_agrees_outside hε p (fun hy => hx ⟨p, hy, rfl⟩)).mp hp
    · intro hd
      exact Or.inl ⟨hd, hx⟩
  have hClAgree (x : X) (hx : x ∉ B) : x ∈ closure E ↔ x ∈ closure D := by
    repeat rw [_root_.mem_closure_iff]
    constructor <;> intro h U hU hxU
    · obtain ⟨y, ⟨hyU, hyB⟩, hy⟩ := h (U ∩ Bᶜ) (hU.inter hB.isOpen_compl) ⟨hxU, hx⟩
      exact ⟨y, hyU, (hAgree y hyB).mp hy⟩
    · obtain ⟨y, ⟨hyU, hyB⟩, hy⟩ := h (U ∩ Bᶜ) (hU.inter hB.isOpen_compl) ⟨hxU, hx⟩
      exact ⟨y, hyU, (hAgree y hyB).mpr hy⟩
  refine ⟨E, hE, ?_, hPre, ?_, ?_⟩
  · apply le_antisymm ?_ hE.subset_interior_closure
    intro x hx
    by_cases h : x ∈ B
    · obtain ⟨y, _, rfl⟩ := h
      change y ∈ chart ⁻¹' interior (closure E) at hx
      rw [hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous,
        hc.isOpenMap.preimage_closure_eq_closure_preimage hc.continuous, hPre, hRegA] at hx
      change y ∈ chart ⁻¹' E
      rwa [hPre]
    · apply (hAgree x h).mpr
      rw [← hReg]
      exact interior_maximal
        (show interior (closure E) ∩ Bᶜ ⊆ closure D from
          fun z hz => (hClAgree z hz.2).mp (interior_subset hz.1))
        (isOpen_interior.inter hB.isOpen_compl) ⟨hx, h⟩
  · intro x hx
    by_contra h
    rcases hx with hx | hx
    · exact hx.2 ((hAgree x h).mp hx.1)
    · exact hx.2 ((hAgree x h).mpr hx.1)
  · intro x hx
    by_cases h : x ∈ B
    · obtain ⟨y, hy, rfl⟩ := h
      right
      change y ∈ chart ⁻¹' frontier E at hx
      rw [hc.isOpenMap.preimage_frontier_eq_frontier_preimage hc.continuous, hPre,
        frontier_above_graph (roundedCorner_contDiff ε).continuous] at hx
      obtain ⟨t, rfl⟩ := hx
      exact ⟨_, ⟨t, hy.1, rfl⟩, rfl⟩
    · left
      rw [hE.frontier_eq] at hx
      rw [hD.frontier_eq]
      exact ⟨(hClAgree x h).mp hx.1, fun hd => hx.2 ((hAgree x h).mpr hd)⟩

/-- In a transverse corner chart, the replacement adds arbitrarily little
physical Hausdorff length and changes the side on an arbitrarily small
area set, while fixing the original frontier outside the chart rectangle. -/
theorem exists_round_corner_with_small_cost {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    (chart : ℝ × ℝ → X) (hc : IsOpenEmbedding chart)
    (hcorner : chart ⁻¹' D = {p | |p.1| < p.2})
    {K : ℝ≥0} (hlip : LipschitzOnWith K chart (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hpoint : μ {chart (0, 0)} = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ E extraTrace changedRegion : Set X,
      IsOpen E ∧ interior (closure E) = E ∧
      chart ⁻¹' E = {p | roundedCorner ε p.1 < p.2} ∧
      frontier E ⊆ frontier D ∪ extraTrace ∧
      (E \ D) ∪ (D \ E) ⊆ changedRegion ∧
      IsClosed changedRegion ∧ changedRegion ⊆ range chart ∧ IsCompact extraTrace ∧
      (Measure.hausdorffMeasure 1 : Measure X) extraTrace ≤ ENNReal.ofReal τ ∧
      μ.real changedRegion ≤ τ := by
  obtain ⟨L, hL⟩ := exists_roundedCorner_hausdorff_length_bound
  let e (n : ℕ) : ℝ := 1 / (n + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hPos (n : ℕ) : 0 < e n := by
    unfold e
    positivity
  have hLe (n : ℕ) : e n ≤ 1 := by
    unfold e
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr
    simp
  have heAnti : Antitone e := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  let U (n : ℕ) : Set X := chart '' cornerBox (e n)
  have hSmallArea : Tendsto (fun n => μ.real (U n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => (μ (U n)).toReal) atTop (𝓝 (μ (∅ : Set X)).toReal) := by
      apply side_area_tendsto_of_decreasing_neighborhoods
        (U := U) (limit := ∅) (interface := {chart (0, 0)}) ?_ ?_ ?_ hpoint
        (fun n => sdiff_subset) (fun _ => by simp)
      · intro i j hij
        apply image_mono
        rintro p ⟨hx, hy⟩
        exact ⟨⟨(neg_le_neg (heAnti hij)).trans hx.1, hx.2.trans (heAnti hij)⟩,
          ⟨(neg_le_neg (heAnti hij)).trans hy.1, hy.2.trans (heAnti hij)⟩⟩
      · intro n
        exact ((isCompact_Icc.prod isCompact_Icc).image hc.continuous).isClosed.measurableSet
      · intro x hx
        obtain ⟨p, _, rfl⟩ := mem_iInter.mp hx 0
        have hp (n : ℕ) : p ∈ cornerBox (e n) := by
          obtain ⟨q, hq, eq⟩ := mem_iInter.mp hx n
          exact hc.injective eq ▸ hq
        have habs₁ (n : ℕ) : |p.1| ≤ e n := abs_le.mpr (hp n).1
        have ht₁ : |p.1| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds he habs₁
        have ht₂ : |p.2| ≤ 0 :=
          le_of_tendsto_of_tendsto' tendsto_const_nhds he (fun n => abs_le.mpr (hp n).2)
        have hzero : p = (0, 0) := Prod.ext
          (abs_eq_zero.mp (le_antisymm ht₁ (abs_nonneg _)))
          (abs_eq_zero.mp (le_antisymm ht₂ (abs_nonneg _)))
        rw [hzero]
        exact mem_singleton _
    simpa only [Measure.real, measure_empty, ENNReal.toReal_zero] using hlim
  have hSmallLength : Tendsto (fun n => (K : ℝ) * (e n * ((L : ℝ) * 2))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      tendsto_const_nhds.mul (he.mul tendsto_const_nhds)
  obtain ⟨n, hnA, hnL⟩ :=
    ((hSmallArea.eventually_lt_const hτ).and (hSmallLength.eventually_lt_const hτ)).exists
  obtain ⟨E, hE, hR, hChart, hChange, hFront⟩ :=
    round_corner_in_open_chart hD hReg chart hc hcorner (hPos n)
  let arc := (fun t => (t, roundedCorner (e n) t)) '' Icc (-e n) (e n)
  have hArc : arc ⊆ cornerBox 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have ha : |x| ≤ 1 := (abs_le.mpr hx).trans (hLe n)
    exact ⟨abs_le.mp ha, abs_le.mp ((abs_roundedCorner_le_abs _ (hPos n) _).trans ha)⟩
  refine ⟨e n, hPos n, E, chart '' arc, U n, hE, hR, hChart, hFront, hChange,
    ((isCompact_Icc.prod isCompact_Icc).image hc.continuous).isClosed, image_subset_range _ _,
    ?_, ?_, hnA.le⟩
  · apply IsCompact.image _ hc.continuous
    exact isCompact_Icc.image (continuous_id.prodMk (roundedCorner_contDiff _).continuous)
  calc
    (Measure.hausdorffMeasure 1 : Measure X) (chart '' arc)
        ≤ (K : ℝ≥0∞) * (Measure.hausdorffMeasure 1 : Measure (ℝ × ℝ)) arc := by
          simpa only [ENNReal.rpow_one] using
            (hlip.mono hArc).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (e n) * ((L : ℝ≥0∞) * 2)) :=
      mul_le_mul_of_nonneg_left (hL (e n) (hPos n)) bot_le
    _ = ENNReal.ofReal ((K : ℝ) * (e n * ((L : ℝ) * 2))) := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_mul (hPos n).le, ENNReal.ofReal_mul L.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
      norm_num
    _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal hnL.le

def cornerSide (above : Bool) (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  if above then {p | g p.1 < p.2} else {p | p.2 < g p.1}

private theorem interior_compl_above_graph {g : ℝ → ℝ} (hg : Continuous g) :
    interior {p : ℝ × ℝ | g p.1 < p.2}ᶜ = {p | p.2 < g p.1} := by
  rw [interior_compl, closure_above_graph hg]
  ext p
  change (¬ g p.1 ≤ p.2) ↔ p.2 < g p.1
  exact not_le

private theorem round_corner_either_side {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    (chart : ℝ × ℝ → X) (hc : IsOpenEmbedding chart) (above : Bool)
    (hcorner : chart ⁻¹' D = cornerSide above abs)
    {K : ℝ≥0} (hlip : LipschitzOnWith K chart (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hpoint : μ {chart (0, 0)} = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ E extraTrace changedRegion : Set X,
      IsOpen E ∧ interior (closure E) = E ∧
      chart ⁻¹' E = cornerSide above (roundedCorner ε) ∧
      frontier E ⊆ frontier D ∪ extraTrace ∧
      (E \ D) ∪ (D \ E) ⊆ changedRegion ∧ IsClosed changedRegion ∧
      changedRegion ⊆ range chart ∧ IsCompact extraTrace ∧
      (Measure.hausdorffMeasure 1 : Measure X) extraTrace ≤ ENNReal.ofReal τ ∧
      μ.real changedRegion ≤ τ := by
  cases above with
  | true =>
      obtain ⟨ε, hε, E, L, U, hE, hER, hEq, hFront, hDiff, hClosed, hRange, hCompact, hLen, hArea⟩ :=
        exists_round_corner_with_small_cost μ hD hReg chart hc (by simpa [cornerSide] using hcorner)
          hlip hpoint hτ
      exact ⟨ε, hε, E, L, U, hE, hER, hEq, hFront, hDiff, hClosed, hRange, hCompact, hLen, hArea⟩
  | false =>
      let V := interior Dᶜ
      have hVC : closure V = Dᶜ := by rw [show V = interior Dᶜ from rfl, interior_compl,
        closure_compl, hReg]
      have hR : interior (closure V) = V := by rw [hVC]
      have hFrontier {S : Set X} (hS : IsOpen S) (hSreg : interior (closure S) = S) :
          frontier (interior Sᶜ) = frontier S := by
        rw [isOpen_interior.frontier_eq, interior_compl, closure_compl, hSreg, hS.frontier_eq]
        ext x
        simp [and_comm]
      have hPreV : chart ⁻¹' V = {p | |p.1| < p.2} := by
        change chart ⁻¹' interior Dᶜ = _
        rw [hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous,
          preimage_compl, hcorner, cornerSide]
        simp only [Bool.false_eq_true, ite_false, interior_compl]
        have he : closure {p : ℝ × ℝ | p.2 < |p.1|} = {p | p.2 ≤ |p.1|} := by
          -- The reflected graph has the same closure formula.
          let flip : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
            Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.neg ℝ)
          have hflip₁ : flip ⁻¹' {p : ℝ × ℝ | -|p.1| < p.2} =
              {p | p.2 < |p.1|} := by
            ext p
            change (-|p.1| < -p.2) ↔ p.2 < |p.1|
            exact neg_lt_neg_iff
          have hflip₂ : flip ⁻¹' {p : ℝ × ℝ | -|p.1| ≤ p.2} =
              {p | p.2 ≤ |p.1|} := by
            ext p
            change (-|p.1| ≤ -p.2) ↔ p.2 ≤ |p.1|
            exact neg_le_neg_iff
          have hC := closure_above_graph continuous_abs.neg
          exact hflip₁ ▸ (flip.preimage_closure _).symm.trans
            ((congrArg (fun A => flip ⁻¹' A) hC).trans hflip₂)
        rw [he]
        ext p
        change (¬ p.2 ≤ |p.1|) ↔ |p.1| < p.2
        exact not_le
      obtain ⟨ε, hε, W, L, U, hW, hWR, hEq, hFront, hDiff, hClosed, hRange, hCompact, hLen, hArea⟩ :=
        exists_round_corner_with_small_cost μ isOpen_interior hR chart hc hPreV hlip hpoint hτ
      let E := interior Wᶜ
      have hER : interior (closure E) = E := by
        rw [show E = interior Wᶜ from rfl, interior_compl, closure_compl, hWR, ← interior_compl]
      have hAgree (x : X) (hx : x ∉ U) : x ∈ W ↔ x ∈ V :=
        ⟨fun h => by by_contra hn; exact hx (hDiff (Or.inl ⟨h, hn⟩)),
          fun h => by by_contra hn; exact hx (hDiff (Or.inr ⟨h, hn⟩))⟩
      have hClAgree (x : X) (hx : x ∉ U) : x ∈ closure W ↔ x ∈ closure V := by
        repeat rw [_root_.mem_closure_iff]
        constructor <;> intro h A hA hxA
        · obtain ⟨y, ⟨hyA, hyU⟩, hy⟩ :=
            h (A ∩ Uᶜ) (hA.inter hClosed.isOpen_compl) ⟨hxA, hx⟩
          exact ⟨y, hyA, (hAgree y hyU).mp hy⟩
        · obtain ⟨y, ⟨hyA, hyU⟩, hy⟩ :=
            h (A ∩ Uᶜ) (hA.inter hClosed.isOpen_compl) ⟨hxA, hx⟩
          exact ⟨y, hyA, (hAgree y hyU).mpr hy⟩
      have hEqE : chart ⁻¹' E = cornerSide false (roundedCorner ε) := by
        change chart ⁻¹' interior Wᶜ = _
        rw [hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous,
          preimage_compl, hEq, interior_compl_above_graph (roundedCorner_contDiff ε).continuous]
        rfl
      have hChange : (E \ D) ∪ (D \ E) ⊆ U := by
        intro x hx
        by_contra hn
        have hmem : x ∈ E ↔ x ∈ D := by
          change x ∈ interior Wᶜ ↔ x ∈ D
          rw [interior_compl, mem_compl_iff, hClAgree x hn, hVC]
          simp
        exact hx.elim (fun h => h.2 (hmem.mp h.1)) (fun h => h.2 (hmem.mpr h.1))
      rw [hFrontier hD hReg] at hFront
      refine ⟨ε, hε, E, L, U, isOpen_interior, hER, hEqE, ?_, hChange, hClosed, hRange, hCompact, hLen, hArea⟩
      exact (hFrontier hW hWR).trans_subset hFront

/-- Smooth a finite family of disjoint transverse-corner charts with one
common budget for extra frontier and one for area change. The original side
is preserved off the union of the selected small supports. -/
theorem round_finite_corners_in_open_charts {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {D : Set X} (hD : IsOpen D) (hReg : interior (closure D) = D)
    {n : ℕ} (chart : Fin n → ℝ × ℝ → X) (above : Fin n → Bool)
    (hc : ∀ i, IsOpenEmbedding (chart i))
    (hdisj : Pairwise fun i j => Disjoint (range (chart i)) (range (chart j)))
    (hcorner : ∀ i, chart i ⁻¹' D = cornerSide (above i) abs)
    (K : Fin n → ℝ≥0)
    (hlip : ∀ i, LipschitzOnWith (K i) (chart i) (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hpoint : ∀ i, μ {chart i (0, 0)} = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ E extraTrace changedRegion : Set X,
      IsOpen E ∧ interior (closure E) = E ∧
      (∀ i, ∃ ε > 0, chart i ⁻¹' E = cornerSide (above i) (roundedCorner ε)) ∧
      frontier E ⊆ frontier D ∪ extraTrace ∧
      (E \ D) ∪ (D \ E) ⊆ changedRegion ∧ IsClosed changedRegion ∧
      changedRegion ⊆ (⋃ i, range (chart i)) ∧ IsCompact extraTrace ∧
      (Measure.hausdorffMeasure 1 : Measure X) extraTrace ≤ ENNReal.ofReal τ ∧
      μ.real changedRegion ≤ τ := by
  classical
  let b := τ / ((n : ℝ) + 1)
  let ν := (Measure.hausdorffMeasure 1 : Measure X)
  have hb : 0 < b := div_pos hτ (by positivity)
  have aux (s : Finset (Fin n)) :
      ∃ E L U : Set X,
        IsOpen E ∧ interior (closure E) = E ∧
        (∀ i ∈ s, ∃ ε > 0, chart i ⁻¹' E = cornerSide (above i) (roundedCorner ε)) ∧
        (∀ i ∉ s, chart i ⁻¹' E = chart i ⁻¹' D) ∧
        frontier E ⊆ frontier D ∪ L ∧
        (E \ D) ∪ (D \ E) ⊆ U ∧ IsClosed U ∧ U ⊆ (⋃ j ∈ s, range (chart j)) ∧ IsCompact L ∧
        ν L ≤ ENNReal.ofReal (b * s.card) ∧ μ.real U ≤ b * s.card := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨D, ∅, ∅, hD, hReg, by simp, by simp, ?_, ?_, isClosed_empty, ?_, isCompact_empty, ?_, ?_⟩ <;>
          simp [Measure.real]
    | @insert i s hin ih =>
        obtain ⟨E, L, U, hE, hER, hEdited, hUnedited, hF, hDiff, hClosed, hSupport, hCompact, hL, hU⟩ := ih
        have hShape : chart i ⁻¹' E = cornerSide (above i) abs :=
          (hUnedited i hin).trans (hcorner i)
        obtain ⟨ε, hε, E', L', U', hE', hE'R, hHere, hF', hDiff', hClosed', hU'range, hCompact', hL', hU'⟩ :=
          round_corner_either_side μ hE hER (chart i) (hc i) (above i) hShape
            (hlip i) (hpoint i) hb
        have hOther (j : Fin n) (hj : j ≠ i) : chart j ⁻¹' E' = chart j ⁻¹' E := by
          ext p
          have hMissing : chart j p ∉ U' :=
            fun hp => Set.disjoint_left.mp (hdisj hj) (mem_range_self p) (hU'range hp)
          change chart j p ∈ E' ↔ chart j p ∈ E
          constructor <;> intro h <;> by_contra hn
          · exact hMissing (hDiff' (Or.inl ⟨h, hn⟩))
          · exact hMissing (hDiff' (Or.inr ⟨h, hn⟩))
        have hCost : b * ((insert i s).card : ℝ) = b * s.card + b := by
          simp only [Finset.card_insert_of_notMem hin, Nat.cast_succ, mul_add, mul_one]
        refine ⟨E', L ∪ L', U ∪ U', hE', hE'R, ?_, ?_, ?_, ?_, hClosed.union hClosed', ?_, hCompact.union hCompact', ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨ε, hε, hHere⟩
          obtain ⟨ε', hε', hEq⟩ := hEdited j hj
          exact ⟨ε', hε', (hOther j (fun eq => hin (eq ▸ hj))).trans hEq⟩
        · intro j hj
          have hji : j ≠ i := fun eq => hj (eq ▸ Finset.mem_insert_self i s)
          have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
          exact (hOther j hji).trans (hUnedited j hjs)
        · intro x hx
          rcases hF' hx with h | h
          · exact (hF h).elim Or.inl (fun hi => Or.inr (Or.inl hi))
          · exact Or.inr (Or.inr h)
        · intro x hx
          rcases hx with hx | hx
          · by_cases h : x ∈ E
            · exact Or.inl (hDiff (Or.inl ⟨h, hx.2⟩))
            · exact Or.inr (hDiff' (Or.inl ⟨hx.1, h⟩))
          · by_cases h : x ∈ E
            · exact Or.inr (hDiff' (Or.inr ⟨h, hx.2⟩))
            · exact Or.inl (hDiff (Or.inr ⟨hx.1, h⟩))
        · rintro x (hx | hx)
          · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hSupport hx)
            exact mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
          · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self i s, hU'range hx⟩
        · rw [hCost, ENNReal.ofReal_add (mul_nonneg hb.le (by positivity)) hb.le]
          exact (measure_union_le _ _).trans (add_le_add hL hL')
        · rw [hCost]
          exact (measureReal_union_le _ _).trans (add_le_add hU hU')
  obtain ⟨E, L, U, hE, hER, hCharts, _, hF, hDiff, hClosed, hSupport, hCompact, hL, hU⟩ := aux Finset.univ
  have hCost : b * ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ τ := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have he : b * ((n : ℝ) + 1) = τ :=
      div_mul_cancel₀ _ (by positivity)
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  refine ⟨E, L, U, hE, hER, fun i => hCharts i (Finset.mem_univ i),
    hF, hDiff, hClosed, ?_, hCompact, hL.trans (ENNReal.ofReal_le_ofReal hCost), hU.trans hCost⟩
  intro x hx
  obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp (hSupport hx)
  exact mem_iUnion.mpr ⟨i, hi⟩

end WP.Spectral.RelativeGeodesic
