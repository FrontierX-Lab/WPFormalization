import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalReducedResolvent

/-! Fixed original waist-dependent eigenspace projection and reduced
resolvent, independently of all physical test coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ModelZeta WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Task2.CriticalMoving.Next

/-- The exact original physical Hilbert carrier at a nonnegative waist. -/
abbrev normalSourceHilbert (F : NormalSourceFamily) (s : ℝ≥0) :=
  let _ := F.discrete s
  let _ := F.free s
  ActualOperator.H (sourceGroup s)

/-- The exact original partial differential graph on the physical carrier. -/
abbrev normalSourceOperator (F : NormalSourceFamily) (s : ℝ≥0) :
    normalSourceHilbert F s →ₗ.[ℂ] normalSourceHilbert F s :=
  let _ := F.discrete s
  let _ := F.free s
  ActualOperator.laplacian (sourceGroup s) (F.graph s)

/-- The genuine original orthogonal small-mode projection on each waist. -/
def normalSourcePoleProjection (F : NormalSourceFamily) (s : ℝ≥0) :
    normalSourceHilbert F s →L[ℂ] normalSourceHilbert F s :=
  (exists_actual_normal_rightHalfPlane_reduced_resolvent F s).choose

/-- The analytic reduced resolvent of the actual original waist graph. -/
def normalSourceReducedResolvent (F : NormalSourceFamily) (s : ℝ≥0) :
    ℂ → normalSourceHilbert F s →L[ℂ] normalSourceHilbert F s :=
  (exists_actual_normal_rightHalfPlane_reduced_resolvent F s).choose_spec.choose

/-- The original operator projection, holomorphy and pole decomposition,
with the same choices for every fixed profile. -/
theorem normalSourceReducedResolvent_spec (F : NormalSourceFamily) (s : ℝ≥0) :
    let A := normalSourceOperator F s
    let v := modelEnergy s.val
    let P := normalSourcePoleProjection F s
    let Q := normalSourceReducedResolvent F s
    IsSelfAdjoint P ∧ (∀ x, P x ∈ eigenspace A v) ∧
    (∀ x ∈ eigenspace A v, P x = x) ∧
    AnalyticOnNhd ℂ Q (rightHalfPlane (1 / 2)) ∧
    ∀ z ∈ rightHalfPlane (1 / 2), z * (1 - z) ≠ (v : ℂ) →
      Q z = (partialResolvent A (z * (1 - z))).comp (1 - P) ∧
      partialResolvent A (z * (1 - z)) = ((v : ℂ) - z * (1 - z))⁻¹ • P + Q z :=
  (exists_actual_normal_rightHalfPlane_reduced_resolvent F s).choose_spec.choose_spec

/-- The original nonreal spectral parameters are dense in the physical right half-plane. -/
theorem rightSpectralParameter_nonreal_dense :
    Dense {z : {z : ℂ // z ∈ rightHalfPlane (1 / 2)} | z.val.im ≠ 0} := by
  intro z
  by_cases hz : z.val.im = 0
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let w : ℂ := z.val + ((ε / 2 : ℝ) : ℂ) * Complex.I
    have hw : w ∈ rightHalfPlane (1 / 2) := by
      have h := z.property
      simpa only [w, rightHalfPlane, mem_ofPred_eq, Complex.add_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using h
    refine ⟨⟨w, hw⟩, ?_, ?_⟩
    · change w.im ≠ 0
      have hn := (half_pos hε).ne'
      simpa only [w, Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, Complex.ofReal_im, hz, mul_zero, mul_one, zero_add, add_zero] using hn
    · change dist z.val w < ε
      rw [dist_comm, dist_eq_norm]
      have he : w - z.val = ((ε / 2 : ℝ) : ℂ) * Complex.I := by dsimp only [w]; abel
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
  · exact subset_closure hz

end WP.V5.Spectral.SchulzeExact
