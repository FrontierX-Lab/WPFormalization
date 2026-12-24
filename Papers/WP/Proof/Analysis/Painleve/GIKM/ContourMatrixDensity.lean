import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-! Bounded multiplication of L² densities in the original contour measure. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory
open scoped BigOperators NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma mulContourDensity_memLp (f w : Lp ℂ 2 μ) {q : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) : MemLp (fun x => f x * w x) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · exact (Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable w)
  · filter_upwards [hw] with x hx
    rw [norm_mul, mul_comm ‖f x‖]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def mulContourDensity (f w : Lp ℂ 2 μ) {q : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) : Lp ℂ 2 μ :=
  (mulContourDensity_memLp f w hw).toLp _

/-- The bounded density product has its original pointwise representative. -/
theorem mulContourDensity_ae (f w : Lp ℂ 2 μ) {q : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) :
    (mulContourDensity f w hw : X → ℂ) =ᵐ[μ] fun x => f x * w x :=
  (mulContourDensity_memLp f w hw).coeFn_toLp

lemma norm_mulContourDensity_le (f w : Lp ℂ 2 μ) {q : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) : ‖mulContourDensity f w hw‖ ≤ q * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hw, (mulContourDensity_memLp f w hw).coeFn_toLp] with x h₁ h₂
  rw [show mulContourDensity f w hw x = f x * w x from h₂, norm_mul, mul_comm ‖f x‖]
  exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)

lemma mulContourDensity_sub (f g w : Lp ℂ 2 μ) {q : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ q) :
    mulContourDensity (f - g) w hw = mulContourDensity f w hw - mulContourDensity g w hw := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub f g,
    Lp.coeFn_sub (mulContourDensity f w hw) (mulContourDensity g w hw),
    (mulContourDensity_memLp (f - g) w hw).coeFn_toLp, (mulContourDensity_memLp f w hw).coeFn_toLp,
    (mulContourDensity_memLp g w hw).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
  rw [h₂, Pi.sub_apply, show mulContourDensity (f - g) w hw x = (f - g) x * w x from h₃,
    show mulContourDensity f w hw x = f x * w x from h₄,
    show mulContourDensity g w hw x = g x * w x from h₅, h₁, Pi.sub_apply, sub_mul]

lemma mulContourDensity_sub_right (f w v : Lp ℂ 2 μ) {qw qv qd : ℝ≥0}
    (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ qw) (hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ qv)
    (hd : ∀ᵐ x ∂μ, ‖(w - v) x‖ ≤ qd) :
    mulContourDensity f (w - v) hd = mulContourDensity f w hw - mulContourDensity f v hv := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub w v,
    Lp.coeFn_sub (mulContourDensity f w hw) (mulContourDensity f v hv),
    mulContourDensity_ae f (w - v) hd, mulContourDensity_ae f w hw,
    mulContourDensity_ae f v hv] with x h₁ h₂ h₃ h₄ h₅
  rw [h₂, Pi.sub_apply, h₃, h₄, h₅, h₁, Pi.sub_apply, mul_sub]

lemma mulContourDensity_zero_right (f : Lp ℂ 2 μ) {q : ℝ≥0}
    (h : ∀ᵐ x ∂μ, ‖(0 : Lp ℂ 2 μ) x‖ ≤ q) :
    mulContourDensity f (0 : Lp ℂ 2 μ) h = 0 := by
  apply Lp.ext
  filter_upwards [mulContourDensity_ae f 0 h,
    Lp.coeFn_zero (E := ℂ) (p := (2 : ℝ≥0∞)) (μ := μ)] with x hf hx
  rw [hf, hx, Pi.zero_apply, mul_zero]

/-- A two-by-two matrix density in L² for a given contour measure. -/
abbrev ContourMatrixDensity (μ : Measure X) := Fin 2 → Fin 2 → Lp ℂ 2 μ

/-- Right multiplication by the bounded matrix jump density. -/
def mulContourMatrixJump (u w : ContourMatrixDensity μ) {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ q) : ContourMatrixDensity μ :=
  fun i j => ∑ k, mulContourDensity (u i k) (w k j) (hw k j)

theorem norm_mulContourMatrixJump_le (u w : ContourMatrixDensity μ) {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ q) :
    ‖mulContourMatrixJump u w hw‖ ≤ 2 * (q : ℝ) * ‖u‖ := by
  have h₀ : 0 ≤ 2 * (q : ℝ) * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h₀).mpr fun j => ?_
  calc
    _ ≤ ∑ k, ‖mulContourDensity (u i k) (w k j) (hw k j)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, (q : ℝ) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hEntry := (norm_le_pi_norm (u i) k).trans (norm_le_pi_norm u i)
      exact (norm_mulContourDensity_le _ _ _).trans (mul_le_mul_of_nonneg_left hEntry q.coe_nonneg)
    _ = _ := by simp [mul_assoc]

theorem mulContourMatrixJump_sub (u v w : ContourMatrixDensity μ) {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ q) :
    mulContourMatrixJump (u - v) w hw =
      mulContourMatrixJump u w hw - mulContourMatrixJump v w hw := by
  funext i j
  simp only [mulContourMatrixJump, Pi.sub_apply, mulContourDensity_sub, Finset.sum_sub_distrib]

theorem mulContourMatrixJump_sub_right (u w v : ContourMatrixDensity μ) {qw qv qd : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ x ∂μ, ‖w i j x‖ ≤ qw) (hv : ∀ i j, ∀ᵐ x ∂μ, ‖v i j x‖ ≤ qv)
    (hd : ∀ i j, ∀ᵐ x ∂μ, ‖(w - v) i j x‖ ≤ qd) :
    mulContourMatrixJump u (w - v) hd = mulContourMatrixJump u w hw - mulContourMatrixJump u v hv := by
  funext i j
  simp only [mulContourMatrixJump, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => mulContourDensity_sub_right _ _ _ (hw k j) (hv k j) (hd k j)

end WP.Analysis.PainleveCauchyActual
