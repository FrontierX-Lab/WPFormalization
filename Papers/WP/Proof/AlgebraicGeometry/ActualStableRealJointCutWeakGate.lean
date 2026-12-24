import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHeight

/-! Invariant cutoffs of any exhausting height and their normal derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


def gate (M : Set E) (H : E → ℝ) (j : ℕ) : E → ℝ :=
  M.indicator (fun x => Real.smoothTransition (j - H x))

variable {M : Set (RealModel d)} {H : RealModel d → ℝ} {x : RealModel d}

theorem gate_unit (M : Set E) (H : E → ℝ) (j : ℕ) (x : E) : ‖gate M H j x‖ ≤ 1 := by
  by_cases hx : x ∈ M
  · rw [gate, indicator_of_mem hx, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  rw [gate, indicator_of_notMem hx, norm_zero]
  exact zero_le_one

theorem gate_off (h : ∀ t : ℝ, ∀ᶠ y in 𝓝 x, y ∈ M → t ≤ H y)
    (j : ℕ) : gate M H j =ᶠ[𝓝 x] 0 := by
  filter_upwards [h j] with y hy
  by_cases hm : y ∈ M
  · rw [gate, indicator_of_mem hm, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr (hy hm)), Pi.zero_apply]
  exact indicator_of_notMem hm _

theorem gate_smooth (hm : M ∈ 𝓝 x) (h : ContDiffAt ℝ 1 H x)
    (j : ℕ) : ContDiffAt ℝ 1 (gate M H j) x := by
  have hf := (Real.smoothTransition.contDiff (n := 1)).contDiffAt
    (x := (j : ℝ) - H x)
  refine (hf.comp x ((contDiffAt_const (c := (j : ℝ))).sub h)).congr_of_eventuallyEq ?_
  filter_upwards [hm] with y hy using indicator_of_mem hy _

theorem gate_near (hm : M ∈ 𝓝 x) (h : ContinuousAt H x) :
    ∀ᶠ j in atTop, gate M H j =ᶠ[𝓝 x] 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (H x + 1))]
    with j hj
  filter_upwards [hm, h.eventually (gt_mem_nhds (show H x < j - (1 : ℝ) by linarith))]
    with y hy hz
  rw [gate, indicator_of_mem hy, Real.smoothTransition.one_of_one_le
    (by linarith [show H y < _ from hz]), Pi.one_apply]

theorem gate_derivative (hm : M ∈ 𝓝 x) (h : ContDiffAt ℝ 1 H x) (j : ℕ)
    {C : ℝ} (hc : ∀ r, ‖fderiv ℝ Real.smoothTransition r‖ ≤ C) :
    ∃ r : ℝ, ‖r‖ ≤ C ∧ fderiv ℝ (gate M H j) x = r • fderiv ℝ H x := by
  let f (y : E) := (j : ℝ) - H y
  let L := fderiv ℝ Real.smoothTransition (f x)
  refine ⟨-L 1, ?_, ?_⟩
  · rw [norm_neg]
    exact (L.le_opNorm 1).trans (by simpa using hc (f x))
  have hf : HasFDerivAt f (-fderiv ℝ H x) x :=
    (h.differentiableAt one_ne_zero).hasFDerivAt.const_sub _
  have hg : gate M H j =ᶠ[𝓝 x] Real.smoothTransition ∘ f := by
    filter_upwards [hm] with y hy using indicator_of_mem hy _
  rw [hg.fderiv_eq,
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (f x)).hasFDerivAt.comp
      x hf |>.fderiv]
  ext v
  change L (-fderiv ℝ H x v) = -L 1 * fderiv ℝ H x v
  rw [map_neg, show L (fderiv ℝ H x v) = fderiv ℝ H x v * L 1 by
    simpa using L.map_smul (fderiv ℝ H x v) (1 : ℝ)]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
