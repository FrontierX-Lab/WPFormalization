import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurn

/-! Continuity and local bounds for the pulled-back angular coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


variable {a : ℝ} {x : RealModel d} {μ δ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {H : RealModel d → Alt d 2} {Ω : Alt d 2}


def angleSize (a : ℝ) (μ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2) (x : V) :=
  if μ x < a then ‖θ x‖ + ‖H x‖ else 0

theorem angleSize_pos (a : ℝ) (μ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2) (x : V) :
    0 ≤ angleSize a μ θ H x := by unfold angleSize; split <;> positivity

theorem BandActive.local_bound (h : BandActive a μ θ H x) :
    ∃ C, ∀ᶠ y in 𝓝 x, angleSize a μ θ H y ≤ C := by
  rcases h with h | ⟨_, hθ, hH⟩
  · refine ⟨0, h.mono fun y hy => ?_⟩
    rw [angleSize, ite_eq_right (not_lt.mpr hy)]
  refine ⟨‖θ x‖ + ‖H x‖ + 1, ?_⟩
  filter_upwards [(hθ.norm.add hH.norm).eventually (gt_mem_nhds
    (show ‖θ x‖ + ‖H x‖ < ‖θ x‖ + ‖H x‖ + 1 from lt_add_one _))] with y hy
  unfold angleSize
  split
  · exact le_of_lt hy
  positivity

theorem BandActive.continuous (h : BandActive a μ θ H x) (hs : ContDiffAt ℝ ∞ δ x)
    (hp : 0 < δ x) : ContinuousAt (turn a μ δ θ H) x := by
  rcases h with h | ⟨hm, ht, hH⟩
  · refine (continuousAt_const (y := (0 : Alt d 2))).congr_of_eventuallyEq ?_
    filter_upwards [h, hs.continuousAt.eventually (lt_mem_nhds hp)] with y hy hδ
    exact turn_zero θ H hδ hy
  have ht' := (continuousAt_const (y := a) |>.sub hm.continuousAt).div hs.continuousAt hp.ne'
  have h₁ : ContinuousAt (fun y => correction a (δ y) (μ y)) x :=
    hs.continuousAt.mul (ramp_smooth.continuous.continuousAt.comp ht')
  have h₂ : ContinuousAt (fun y => factor a (δ y) (μ y)) x :=
    continuousAt_const.sub ((ramp_smooth.continuous_deriv (by simp)).continuousAt.comp ht')
  have h₃ := ((h₂.sub (continuousAt_const (y := (1 : ℝ)))).smul (hm.continuousAt_fderiv (by
    simp))).add
    ((slope_continuous.continuousAt.comp ht').smul (hs.continuousAt_fderiv (by simp)))
  have h₄ := ((ContinuousLinearMap.smulRightL ℝ V (Alt d 1)).continuous.continuousAt.comp
    h₃).clm_apply ht
  exact (h₁.smul hH).add
    ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      h₄)

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
