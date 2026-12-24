import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSlides

/-! All cyclic translates are controlled by the neighboring two traces. -/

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

open WP.Geometry.HyperbolicModel.Axial.Classification

def rate (A : SL(2, ℝ)) := Real.exp (-(traceLength A / 2))

theorem rate_pos (A : SL(2, ℝ)) : 0 < rate A := Real.exp_pos _

theorem rate_spec {A : SL(2, ℝ)} (h : 2 ≤ |tau A|) :
    rate A ≤ 1 ∧ |tau A| = rate A + (rate A)⁻¹ := by
  rw [rate, traceLength, Matrix.trace_fin_two]
  change _ ≤ _ ∧ |tau A| =
    Real.exp (-(2 * Real.arcosh (|tau A| / 2) / 2)) +
    (Real.exp (-(2 * Real.arcosh (|tau A| / 2) / 2)))⁻¹
  have ht : 1 ≤ |tau A| / 2 := by linarith
  unfold tau at *
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.arcosh_nonneg ht)), ?_⟩
  rw [← Real.exp_neg, neg_neg]
  have hc := Real.cosh_arcosh ht
  rw [Real.cosh_eq] at hc
  linarith

theorem rate_anti {A B : SL(2, ℝ)} (hA : 2 ≤ |tau A|) (h : |tau A| ≤ |tau B|) :
    rate B ≤ rate A := by
  unfold rate traceLength
  simp only [Matrix.trace_fin_two]
  unfold tau at *
  rw [Real.exp_le_exp, neg_le_neg_iff]
  gcongr
  rw [Real.arcosh_le_arcosh (by linarith) (by linarith)]
  linarith

structure neighbors (A : SL(2, ℝ)) (x : ℝ) : Prop where
  signs : aligned A
  length : 0 < x
  left : 2 ≤ tau A
  right : tau (slide A (-x)) ≤ -2

variable {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x)

theorem neighbors.left_spec (H : neighbors A x) :
    rate A ≤ 1 ∧ tau A = rate A + (rate A)⁻¹ := by
  have h := rate_spec (H.left.trans (le_abs_self _))
  rwa [abs_of_pos (by linarith [H.left] : 0 < tau A)] at h

theorem neighbors.right_spec (H : neighbors A x) :
    rate (slide A (-x)) ≤ 1 ∧
      -tau (slide A (-x)) = rate (slide A (-x)) + (rate (slide A (-x)))⁻¹ := by
  have h : 2 ≤ -tau (slide A (-x)) := by linarith [H.right]
  have he := rate_spec (h.trans (neg_le_abs _))
  rwa [abs_of_neg (by linarith : tau (slide A (-x)) < 0)] at he

def ldiff (A : SL(2, ℝ)) (s : ℝ) := A 0 0 - A 1 0 * Real.exp s
def rdiff (A : SL(2, ℝ)) (s : ℝ) := -A 1 1 - -A 0 1 / Real.exp s

theorem ldiff_slide (A : SL(2, ℝ)) (t s : ℝ) :
    ldiff (slide A t) s = ldiff A s * Real.exp (t / 2) := by
  obtain ⟨e, _, f, _⟩ := slide_entries A t
  rw [ldiff, ldiff, e, f]
  ring

theorem rdiff_slide (A : SL(2, ℝ)) (t s : ℝ) :
    rdiff (slide A t) s = rdiff A s / Real.exp (t / 2) := by
  obtain ⟨_, e, _, f⟩ := slide_entries A t
  rw [rdiff, rdiff, e, f]
  ring

end WP.Geometry.HyperbolicGaps.Normal
