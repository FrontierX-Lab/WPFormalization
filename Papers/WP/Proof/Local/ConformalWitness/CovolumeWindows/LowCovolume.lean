import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.GeneratedWindows
import Papers.WP.Proof.Local.SamplingFamily.Dirichlet
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

noncomputable section
open Set MeasureTheory Filter Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CovolumeWindows

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.BallBorel

/-- A genuine finite full configuration generates a discrete TF subgroup
with bounded ACTUAL quotient area. This is not a genus/covolume label. -/
def LowCovolume (M : ℝ≥0∞) (q : Configuration PSL2) : Prop :=
  ∃ h : ValidGenerated q, area (generatedSurface ⟨q, h⟩) univ ≤ M

theorem measurableSet_lowCovolume (M : ℝ≥0∞) :
    MeasurableSet {q : Configuration PSL2 | LowCovolume M q} := by
  let := ClassicalTopology.secondCountableSubgroupState
  let E : Set GoodConfiguration := {q | area (generatedSurface q) univ ≤ M}
  have hE : MeasurableSet E := measurableSet_le
    (SamplingFamily.measurable_areaMass.comp measurable_generatedSurface) measurable_const
  have he : {q : Configuration PSL2 | LowCovolume M q} = Subtype.val '' E := by
    ext q
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨⟨q, h⟩, hh, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, hq⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe measurableSet_goodConfiguration).measurableSet_image' hE

/-- Detection of an actual generated subgroup of small covolume forces
small area for the ORIGINAL ambient group, by the proved real domain inclusion. -/
theorem area_le_of_lowCovolume_window (Gamma : SurfaceGroup) (N : ℕ) (M : ℝ≥0∞)
    (h : LowCovolume M (actualFullWindow Gamma N)) : area Gamma univ ≤ M := by
  obtain ⟨hq, hqA⟩ := h
  exact (actualArea_le_of_subgroup (generatedSurface ⟨actualFullWindow Gamma N, hq⟩)
    Gamma (generated_full_window_le Gamma N)).trans hqA

/-- EVERY finite-area FG original group is detected by ONE natural bound
and ONE complete window. The generatedSurface equals that SAME group. -/
theorem fg_finite_area_detected (Gamma : SurfaceGroup) (hfg : Gamma.val.group.FG)
    (hfinite : area Gamma univ ≠ ⊤) :
    ∃ M N : ℕ, LowCovolume (M : ℝ≥0∞) (actualFullWindow Gamma N) := by
  obtain ⟨N, hN, heq⟩ := fg_exists_generatedSurface_eq Gamma hfg
  obtain ⟨M, hM⟩ := exists_nat_ge (area Gamma univ).toReal
  have hb : area Gamma univ ≤ (M : ℝ≥0∞) := by
    calc
      _ = ENNReal.ofReal (area Gamma univ).toReal := (ENNReal.ofReal_toReal hfinite).symm
      _ ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal hM
      _ = (M : ℝ≥0∞) := by simp
  refine ⟨M, N, hN, ?_⟩
  rw [heq]
  exact hb

/-- Actual full-window TV transfers absence of bounded-covolume generated
subgroups from prelimit ACTUAL-area escape; no tuple selector is required. -/
theorem lowCovolume_window_null_of_area_escape
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hEscape : ∀ M : ℕ, ∀ᶠ k in atTop,
      (nu k) {Gamma | area Gamma univ ≤ (M : ℝ≥0∞)} = 0)
    (M N : ℕ) : mu {Gamma | LowCovolume (M : ℝ≥0∞) (actualFullWindow Gamma N)} = 0 := by
  let s : Set (Configuration PSL2) := {q | LowCovolume (M : ℝ≥0∞) q}
  have hs : MeasurableSet s := measurableSet_lowCovolume _
  have hz : ∀ᶠ k in atTop, (nu k).map (fun Gamma => actualFullWindow Gamma N) s = 0 := by
    filter_upwards [hEscape M] with k hk
    rw [Measure.map_apply (measurable_actual_full_window N) hs]
    apply measure_mono_null _ hk
    intro Gamma hGamma
    exact area_le_of_lowCovolume_window Gamma N _ hGamma
  have hb : ∀ᶠ k in atTop,
      ((mu.map (fun Gamma => actualFullWindow Gamma N)) s).toReal ≤
        totalVariationDistance ((nu k).map (fun Gamma => actualFullWindow Gamma N))
          (mu.map (fun Gamma => actualFullWindow Gamma N)) := by
    filter_upwards [hz] with k hk
    have h := TVProof.event_le_totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N)) s hs
    simpa only [hk, ENNReal.toReal_zero, zero_sub, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg] using h
  have he : ((mu.map (fun Gamma => actualFullWindow Gamma N)) s).toReal = 0 :=
    le_antisymm (ge_of_tendsto (hTV N) hb) ENNReal.toReal_nonneg
  have hm := (measureReal_eq_zero_iff
    (measure_ne_top (mu.map (fun Gamma => actualFullWindow Gamma N)) s)).mp he
  rw [Measure.map_apply (measurable_actual_full_window N) hs] at hm
  exact hm

/-- A precise independent prefix of infinite area: almost surely an FG
limiting group has infinite ACTUAL area. Finite-area=>FG is NOT assumed here. -/
theorem ae_fg_implies_infinite_area_of_full_window_tv
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hEscape : ∀ M : ℕ, ∀ᶠ k in atTop,
      (nu k) {Gamma | area Gamma univ ≤ (M : ℝ≥0∞)} = 0) :
    ∀ᵐ Gamma ∂mu, Gamma.val.group.FG → area Gamma univ = ⊤ := by
  have hall : ∀ᵐ Gamma ∂mu, ∀ M N : ℕ,
      ¬ LowCovolume (M : ℝ≥0∞) (actualFullWindow Gamma N) := by
    apply ae_all_iff.mpr
    intro M
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    simpa only [not_not] using lowCovolume_window_null_of_area_escape mu nu hTV hEscape M N
  filter_upwards [hall] with Gamma hGamma
  intro hfg
  by_contra hfinite
  obtain ⟨M, N, h⟩ := fg_finite_area_detected Gamma hfg hfinite
  exact hGamma M N h

end WP.V5.Local.ConformalWitness.CovolumeWindows
