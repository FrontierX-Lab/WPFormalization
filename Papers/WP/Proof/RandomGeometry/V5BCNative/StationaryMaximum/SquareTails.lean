import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.FiniteMaximum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! True L2 square-tail integrability and vanishing, without extra moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryMaximum

def tailSquare (x r : ℝ) : ℝ := if r < |x| then x^2 else 0
lemma tailSquare_nonneg (x r : ℝ) : 0 ≤ tailSquare x r := by
  unfold tailSquare;split_ifs;exact sq_nonneg _;exact le_refl _
lemma tailSquare_le (x r : ℝ) : tailSquare x r ≤ x^2 := by
  unfold tailSquare;split_ifs;exact le_refl _;exact sq_nonneg _
lemma measurable_tailSquare {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (hm : Measurable X) (r : ℝ) : Measurable (fun ω => tailSquare (X ω) r) :=
  (hm.pow_const 2).ite (measurableSet_lt measurable_const hm.abs) measurable_const
lemma integrable_tailSquare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (hm : Measurable X) (h2 : Integrable (fun ω => (X ω)^2) μ) (r : ℝ) :
    Integrable (fun ω => tailSquare (X ω) r) μ := by
  refine h2.mono' (measurable_tailSquare X hm r).aestronglyMeasurable ?_
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (tailSquare_nonneg _ _)];exact tailSquare_le _ _)

theorem square_tail_integral_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hm : Measurable X)
    (h2 : Integrable (fun ω => (X ω)^2) μ) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ∫ ω, tailSquare (X ω) (r n) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=μ)
    (bound:=fun ω => (X ω)^2) (f:=fun _ => (0 : ℝ))
    (fun n => (measurable_tailSquare X hm (r n)).aestronglyMeasurable) h2
    (fun n => ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (tailSquare_nonneg _ _)];exact tailSquare_le _ _))
    (ae_of_all _ (fun ω => by
      have he : ∀ᶠ n in atTop, tailSquare (X ω) (r n)=0 :=
        ((tendsto_atTop.1 hr) |X ω|).mono (fun n hn => by simp only [tailSquare,ite_eq_right (not_lt.mpr hn)])
      exact tendsto_const_nhds.congr' (he.mono (fun _ hn => hn.symm))))
  simpa only [integral_zero] using h

end WP.V5.Brownian.BC.StationaryMaximum
