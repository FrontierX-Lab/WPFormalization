import Papers.WP.Proof.Geometry.CompactBallRestriction.RestrictedProkhorov
import Mathlib.MeasureTheory.Measure.Continuity

/-! Shrinking ORIGINAL radial shells have zero limiting mass precisely at a
null sphere. No equality of supports of restricted measures is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.CompactBallRestriction
variable {Z : Type*} [MetricSpace Z]

theorem radialShell_mono (b : Z) (r : ℝ) {δ ε : ℝ} (h : δ ≤ ε) :
    radialShell b r δ ⊆ radialShell b r ε := by
  rintro x ⟨hx,hn⟩
  change dist x b ≤ r+2*δ at hx
  change ¬dist x b < r-2*δ at hn
  refine ⟨?_,?_⟩
  · change dist x b ≤ r+2*ε
    linarith
  · change ¬dist x b < r-2*ε
    linarith

theorem biInter_radialShell (b : Z) (r : ℝ) :
    (⋂ δ > (0 : ℝ), radialShell b r δ) = sphere b r := by
  ext x
  simp only [mem_iInter,mem_sphere]
  constructor
  · intro hx
    have hle : dist x b ≤ r := by
      by_contra hn
      have hh := (hx ((dist x b-r)/4) (by linarith)).1
      change dist x b ≤ r+2*((dist x b-r)/4) at hh
      linarith
    have hge : r ≤ dist x b := by
      by_contra hn
      have hh := (hx ((r-dist x b)/4) (by linarith)).2
      change ¬dist x b < r-2*((r-dist x b)/4) at hh
      linarith
    exact le_antisymm hle hge
  · intro hx δ hδ
    refine ⟨?_,?_⟩
    · change dist x b ≤ r+2*δ
      linarith
    · change ¬dist x b < r-2*δ
      linarith

variable [MeasurableSpace Z] [OpensMeasurableSpace Z]

theorem radialShell_mass_tendsto_zero (μ : Measure Z) [IsFiniteMeasure μ]
    (b : Z) (r : ℝ) (hnull : μ (sphere b r) = 0) :
    Tendsto (fun δ : ℝ => μ (radialShell b r δ)) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_measure_biInter_gt (μ := μ) (s := radialShell b r) (a := 0)
    (fun _ _ => (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet).nullMeasurableSet)
    (fun _ _ _ h => radialShell_mono b r h)
    ⟨1,by norm_num,measure_ne_top μ _⟩
  simpa only [biInter_radialShell, hnull, Function.comp_def] using ht

end WP.V5.MeasuredGeometry.CompactBallRestriction
