import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTest
import Papers.WP.Proof.Geometry.FrameOrientation

/-! Right translation along the initial boundary and the unique trace sign change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

def slide (A : SL(2, ℝ)) (s : ℝ) := A * diagonal s

theorem slide_add (A : SL(2, ℝ)) (s t : ℝ) :
    slide (slide A s) t = slide A (s + t) := by
  rw [slide, slide, slide, diagonal_add, mul_assoc]

@[simp] theorem slide_zero (A : SL(2, ℝ)) : slide A 0 = A := by
  have h : diagonal 0 = 1 := by
    apply mul_left_cancel (a := diagonal 0)
    rw [mul_one, ← diagonal_add, add_zero]
  rw [slide, h, mul_one]

theorem slide_entries (A : SL(2, ℝ)) (t : ℝ) :
    slide A t 0 0 = A 0 0 * Real.exp (t / 2) ∧
    slide A t 0 1 = A 0 1 / Real.exp (t / 2) ∧
    slide A t 1 0 = A 1 0 * Real.exp (t / 2) ∧
    slide A t 1 1 = A 1 1 / Real.exp (t / 2) := by
  simp [slide, diagonal_val, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

theorem slide_aligned {A : SL(2, ℝ)} (h : aligned A) (t : ℝ) : aligned (slide A t) := by
  obtain ⟨e, f, g, k⟩ := slide_entries A t
  obtain ⟨ha, hb, hc, hd⟩ := h
  rw [aligned, e, f, g, k]
  exact ⟨by positivity, div_neg_of_neg_of_pos hb (Real.exp_pos _), by positivity,
    div_neg_of_neg_of_pos hd (Real.exp_pos _)⟩

theorem tau_slide_strict {A : SL(2, ℝ)} (h : aligned A) :
    StrictMono fun t => tau (slide A t) := by
  intro t u htu
  obtain ⟨e, _, _, f⟩ := slide_entries A t
  obtain ⟨e', _, _, f'⟩ := slide_entries A u
  have hq := Real.exp_lt_exp.mpr (show t / 2 < u / 2 by linarith)
  change tau (slide A t) < tau (slide A u)
  rw [tau, tau, e, f, e', f']
  exact add_lt_add (mul_lt_mul_of_pos_left hq h.1)
    ((div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr
      (mul_lt_mul_of_neg_left hq h.2.2.2))

theorem sign_change {A : SL(2, ℝ)} (h : aligned A) {x : ℝ} (hx : 0 < x)
    (ht : ∀ k : ℤ, 2 ≤ |tau (slide A (k * x))|) :
    ∃ k : ℤ, 2 ≤ tau (slide A (k * x)) ∧ tau (slide (slide A (k * x)) (-x)) ≤ -2 := by
  let b := Real.log (-A 1 1 / A 0 0)
  have hn : tau (slide A b) = 0 := by
    obtain ⟨e, _, _, f⟩ := slide_entries A b
    have he : Real.exp (b / 2) * Real.exp (b / 2) = -A 1 1 / A 0 0 := by
      rw [← Real.exp_add, add_halves, Real.exp_log
        (div_pos (neg_pos.mpr h.2.2.2) h.1)]
    rw [tau, e, f, add_eq_zero_iff_eq_neg, ← neg_div, eq_div_iff (Real.exp_ne_zero _),
      mul_assoc, he, mul_div_cancel₀ _ h.1.ne']
  let k : ℤ := ⌊b / x⌋ + 1
  have hlo : ((k - 1 : ℤ) : ℝ) * x ≤ b := by
    rw [show k - 1 = ⌊b / x⌋ by unfold k; omega]
    exact (le_div_iff₀ hx).mp (Int.floor_le _)
  have hhi : b < (k : ℝ) * x := by
    apply (div_lt_iff₀ hx).mp
    simp only [k, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have h₁ := ht k
  have h₂ := ht (k - 1)
  rw [abs_of_pos (hn ▸ tau_slide_strict h hhi : 0 < tau (slide A (k * x)))] at h₁
  rw [abs_of_nonpos ((tau_slide_strict h).monotone hlo |>.trans_eq hn)] at h₂
  refine ⟨k, h₁, ?_⟩
  rw [slide_add, show (k : ℝ) * x + -x = ((k - 1 : ℤ) : ℝ) * x by push_cast; ring]
  linarith

end WP.Geometry.HyperbolicGaps.Normal
