import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPModelLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleOverlap

/-! A single logarithm of the fibre derivative works throughout a parameter neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

theorem log_branch {r : ℂ} (hr : r ≠ 0) :
    ∃ l : ℂ → ℂ, ∀ᶠ w in 𝓝 r, ContDiffAt ℂ ∞ l w ∧ Complex.exp (l w) = w := by
  refine ⟨fun w => Complex.log (w / r) + Complex.log r, ?_⟩
  have h : r / r ∈ Complex.slitPlane := by
    rw [div_self hr]
    exact Complex.one_mem_slitPlane
  have hc : Continuous (fun w => w / r) := continuous_id.div_const r
  filter_upwards [(hc.tendsto _).eventually (Complex.isOpen_slitPlane.eventually_mem h),
    eventually_ne_nhds hr] with w hw hn
  constructor
  · exact ((Complex.contDiffAt_log hw).comp w (contDiffAt_id.div_const r)).add contDiffAt_const
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hn hr), Complex.exp_log hr, div_mul_cancel₀ _
    hr]

theorem derivative_ne {g : ℂ → ℂ} {a : ℝ} {z : ℂ} (h : PullMetric a g z) :
    deriv g z ≠ 0 := by
  have hy := h.1
  have he := h.2.2
  intro hn
  rw [hn, map_zero] at he
  exact (show 0 < 2 * Real.exp a * (g z).im ^ 2 by positivity).ne' he

theorem pull_density {g : ℂ → ℂ} {a : ℝ} {z l : ℂ} (h : PullMetric a g z)
    (hl : Complex.exp l = deriv g z) : a = chartDensity l (g z).im := by
  have he := h.2.2
  rw [← hl, Complex.normSq_eq_norm_sq, Complex.norm_exp] at he
  have hy := h.1
  have hr := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow, Real.log_exp] at hr
  norm_num at hr
  unfold chartDensity
  linarith

theorem fibre_second {g : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w) :
    DifferentiableAt ℂ (deriv g) z := by
  obtain ⟨U, hu, ho, hz⟩ := mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ g U := fun _ hw => (hu hw).differentiableWithinAt
  exact (hd.deriv ho).differentiableAt (ho.mem_nhds hz)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
