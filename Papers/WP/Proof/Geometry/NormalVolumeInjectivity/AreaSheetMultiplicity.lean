import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! A lower bound for area counted with multiplicity by disjoint source sheets. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

/-- Each of the specified distinct preimages contributes one unit to the
sum of indicators of sheet images. -/
private theorem nat_le_tsum_image_indicators {X Y : Type*} {E : X → Y}
    {D : ℕ → Set X}
    (hInj : ∀ n, InjOn E (D n)) {N : ℕ} {x : Fin N → X} (hx : Injective x)
    (hSrc : ∀ j, x j ∈ ⋃ n, D n) {q : Y} (hImage : ∀ j, E (x j) = q) :
    (N : ℝ≥0∞) ≤ ∑' n, (E '' D n).indicator (fun _ => (1 : ℝ≥0∞)) q := by
  classical
  choose c hc using fun j => mem_iUnion.mp (hSrc j)
  have hC : Injective c := by
    intro j k hSame
    apply hx
    apply hInj (c j) (hc j) (hSame.symm ▸ hc k)
    exact (hImage j).trans (hImage k).symm
  let f (n : ℕ) := (E '' D n).indicator (fun _ => (1 : ℝ≥0∞)) q
  have hOne (j : Fin N) : f (c j) = 1 := by
    have hj : q ∈ E '' D (c j) := ⟨x j, hc j, hImage j⟩
    exact indicator_of_mem hj _
  calc
    (N : ℝ≥0∞) = ∑' j : Fin N, f (c j) := by simp [hOne]
    _ ≤ ∑' n, f n := ENNReal.tsum_comp_le_tsum_of_injective hC f

/-- If every target point of a measurable set has at least `N` distinct
preimages in measurable injective sheets, its area times `N`
is bounded by the sum of the areas of their images. -/
theorem area_mul_le_tsum_area_of_injective_sheets {X Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {E : X → Y} {D : ℕ → Set X}
    (hInj : ∀ n, InjOn E (D n))
    (hMeas : ∀ n, MeasurableSet (E '' D n)) {V : Set Y} (hV : MeasurableSet V) (N : ℕ)
    (hPre : ∀ q ∈ V, ∃ x : Fin N → X, Injective x ∧
      (∀ j, x j ∈ ⋃ n, D n) ∧ ∀ j, E (x j) = q) :
    (N : ℝ≥0∞) * μ V ≤ ∑' n, μ (E '' D n) := by
  classical
  let f (n : ℕ) := (E '' D n).indicator (fun _ => (1 : ℝ≥0∞))
  have hF (n : ℕ) : Measurable (f n) := measurable_const.indicator (hMeas n)
  have hL (q : Y) : V.indicator (fun _ => (N : ℝ≥0∞)) q ≤ ∑' n, f n q := by
    by_cases hq : q ∈ V
    · rw [indicator_of_mem hq]
      obtain ⟨x, hx, hD, hE⟩ := hPre q hq
      exact nat_le_tsum_image_indicators hInj hx hD hE
    · simp [hq]
  calc
    (N : ℝ≥0∞) * μ V = ∫⁻ q, V.indicator (fun _ => (N : ℝ≥0∞)) q ∂μ := by
      rw [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ q, ∑' n, f n q ∂μ := lintegral_mono hL
    _ = ∑' n, μ (E '' D n) := by
      rw [lintegral_tsum (fun n => (hF n).aemeasurable)]
      congr 1
      funext n
      rw [show f n = (E '' D n).indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hMeas n), lintegral_const, Measure.restrict_apply_univ, one_mul]

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
