import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Lévy–Prokhorov Cauchy sequences of finite measures on one compact
metric carrier converge for the actual unnormalized distance. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private theorem eventual_measure_lt_add_of_finite_weak_tendsto
    {F : Filter ℕ} {μ : FiniteMeasure Z} {u : ℕ → FiniteMeasure Z}
    (h : Tendsto u F (𝓝 μ)) {K : Set Z} (hK : IsClosed K) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ m in F, (u m : Measure Z) K < (μ : Measure Z) K + δ :=
  eventually_lt_of_limsup_lt ((FiniteMeasure.limsup_measure_closed_le_of_tendsto h hK).trans_lt
    (ENNReal.lt_add_right (measure_lt_top (μ : Measure Z) K).ne (ne_of_gt hδ)))

private theorem finite_weak_tendsto_measure_univ
    {F : Filter ℕ} {μ : FiniteMeasure Z} {u : ℕ → FiniteMeasure Z}
    (h : Tendsto u F (𝓝 μ)) :
    Tendsto (fun m => (u m : Measure Z) univ) F (𝓝 ((μ : Measure Z) univ)) := by
  simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
    (ENNReal.continuous_coe.tendsto μ.mass).comp h.mass

/-- A weak cluster point of a Lévy–Prokhorov Cauchy sequence is the
actual limit in Lévy–Prokhorov distance. -/
theorem prokhorov_converges_of_cauchy_of_finite_weak_cluster
    (u : ℕ → FiniteMeasure Z) (μ : FiniteMeasure Z) {F : Filter ℕ} [F.NeBot]
    (hF : F ≤ atTop) (hWeak : Tendsto u F (𝓝 μ))
    (hC : CauchySeq (fun n => LevyProkhorov.ofMeasure (u n))) :
    Tendsto (fun n => levyProkhorovDist (u n : Measure Z) μ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall (fun n => hr.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := div_pos hε (by norm_num)
  let q := ENNReal.ofReal d
  have hq : 0 < q := ENNReal.ofReal_pos.mpr hd
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC d hd
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNear : ∀ᶠ m in F, levyProkhorovEDist (u n : Measure Z) (u m : Measure Z) < q := by
    filter_upwards [hF (eventually_ge_atTop N)] with m hm
    have hh := hN n hn m hm
    change levyProkhorovDist (u n : Measure Z) (u m : Measure Z) < d at hh
    unfold levyProkhorovDist at hh
    exact (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by rwa [ENNReal.toReal_ofReal hd.le])
  have hMass : (μ : Measure Z) univ ≤ (u n : Measure Z) univ + q := by
    apply le_of_tendsto (finite_weak_tendsto_measure_univ hWeak)
    filter_upwards [hNear] with m hm
    have h := right_measure_le_of_levyProkhorovEDist_lt hm MeasurableSet.univ
    exact h.trans (add_le_add (measure_mono (subset_univ _)) le_rfl)
  have hBound : levyProkhorovEDist (u n : Measure Z) μ ≤ ENNReal.ofReal (3 * d) := by
    apply levyProkhorovEDist_le_of_forall
    intro b A hb hbTop hA
    have hRad : 3 * d < b.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hb.bot_lt.ne' hbTop.ne)).mp
        (by rwa [ENNReal.ofReal_toReal hbTop.ne])
    have hRad₀ : 0 < b.toReal := by linarith
    have hQ : q.toReal = d := ENNReal.toReal_ofReal hd.le
    have h3 : q + q + q ≤ b := by
      rw [show q + q + q = ENNReal.ofReal (3 * d) by
        dsimp only [q]; rw [← ENNReal.ofReal_add hd.le hd.le,
          ← ENNReal.ofReal_add (by positivity) hd.le]; congr 1 <;> ring]
      exact hb.le
    have h2 : q + q ≤ b := (le_add_right le_rfl).trans h3
    constructor
    · let K := cthickening d A
      obtain ⟨m, hm, hmK⟩ := (hNear.and
        (eventual_measure_lt_add_of_finite_weak_tendsto hWeak
          (isClosed_cthickening : IsClosed K) hq)).exists
      have h := left_measure_le_of_levyProkhorovEDist_lt hm hA
      rw [hQ] at h
      calc
        _ ≤ (u m : Measure Z) K + q :=
          h.trans (add_le_add (measure_mono (thickening_subset_cthickening d A)) le_rfl)
        _ ≤ ((μ : Measure Z) K + q) + q := add_le_add hmK.le le_rfl
        _ ≤ (μ : Measure Z) (thickening b.toReal A) + b := by
          rw [add_assoc]
          exact add_le_add (measure_mono (cthickening_subset_thickening' hRad₀ (by linarith) A)) h2
    · let T := thickening b.toReal A
      let K := (thickening (b.toReal / 2) A)ᶜ
      have hT : MeasurableSet T := isOpen_thickening.measurableSet
      have hK : IsClosed K := isOpen_thickening.isClosed_compl
      have hContain : thickening d Tᶜ ⊆ K := by
        intro z hz htz
        obtain ⟨w, hw, hwz⟩ := mem_thickening_iff.mp hz
        obtain ⟨x, hx, hxz⟩ := mem_thickening_iff.mp htz
        apply hw
        refine mem_thickening_iff.mpr ⟨x, hx, ?_⟩
        have h := dist_triangle w z x
        rw [dist_comm w z] at h
        linarith
      have hKA : K ⊆ Aᶜ := compl_subset_compl.mpr
        (self_subset_thickening (by linarith) A)
      obtain ⟨m, hm, hmK⟩ := (hNear.and
        (eventual_measure_lt_add_of_finite_weak_tendsto hWeak hK hq)).exists
      have h := left_measure_le_of_levyProkhorovEDist_lt hm hT.compl
      rw [hQ] at h
      have hCompl : (u n : Measure Z) Tᶜ ≤ (μ : Measure Z) Aᶜ + (q + q) := by
        calc
          _ ≤ (u m : Measure Z) K + q := h.trans (add_le_add (measure_mono hContain) le_rfl)
          _ ≤ ((μ : Measure Z) K + q) + q := add_le_add hmK.le le_rfl
          _ ≤ _ := by rw [add_assoc]; exact add_le_add (measure_mono hKA) le_rfl
      apply ENNReal.le_of_add_le_add_right (measure_ne_top (u n : Measure Z) Tᶜ)
      calc
        _ ≤ (μ : Measure Z) A + ((μ : Measure Z) Aᶜ + (q + q)) := add_le_add le_rfl hCompl
        _ = (μ : Measure Z) univ + (q + q) := by
          rw [← add_assoc, measure_add_measure_compl hA]
        _ ≤ ((u n : Measure Z) univ + q) + (q + q) := add_le_add hMass le_rfl
        _ ≤ ((u n : Measure Z) T + b) + (u n : Measure Z) Tᶜ := by
          rw [← measure_add_measure_compl (μ := (u n : Measure Z)) hT]
          have hh := add_le_add_left (add_le_add_left h3 ((u n : Measure Z) Tᶜ))
            ((u n : Measure Z) T)
          simpa only [add_assoc, add_left_comm, add_comm] using hh
  have hDist := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ 3 * d) hBound
  exact hDist.trans_lt (by dsimp [d]; linarith)

/-- Compact ambient support and bounded masses supply a weak cluster
point, which completes the actual finite-measure Lévy–Prokhorov sequence. -/
theorem exists_finite_prokhorov_limit_of_compact [CompactSpace Z]
    (u : ℕ → FiniteMeasure Z) (hC : CauchySeq (fun n => LevyProkhorov.ofMeasure (u n)))
    (M : ℝ≥0) (hM : ∀ᶠ n in atTop, (u n).mass ≤ M) :
    ∃ μ : FiniteMeasure Z,
      Tendsto (fun n => levyProkhorovDist (u n : Measure Z) μ) atTop (𝓝 0) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Z M
  have hMem : {μ : FiniteMeasure Z | μ.mass ≤ M} ∈ F.map u := hF hM
  obtain ⟨μ, _, hWeak⟩ := hK.ultrafilter_le_nhds' (F.map u) hMem
  exact ⟨μ, prokhorov_converges_of_cauchy_of_finite_weak_cluster u μ hF hWeak hC⟩

end WP.V5.MeasuredGeometry.PolishConstruction
