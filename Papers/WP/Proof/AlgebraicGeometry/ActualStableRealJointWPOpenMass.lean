import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenTranslate
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


local notation "V" => Fin (r + 1) → ℝ
local notation "b" => Pi.basisFun ℝ (Fin (r + 1))

theorem mass_zero {K : Set V} (hK : IsCompact K) {f : V → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    {z : V} (he : ∀ y ∈ frontier K, f y + z ∉ tsupport ψ) :
    fderiv ℝ (mass K f ψ) z = 0 := by
  have hj := continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  have hd := hψ.continuous_fderiv (by simp)
  have hi : IntegrableOn (fun y => (fderiv ℝ f y).det • fderiv ℝ ψ (f y + z)) K volume :=
    (hj.smul (hd.comp (hf.continuous.add continuous_const))).continuousOn.integrableOn_compact hK
  rw [(derivative_mass hK hf hψ hs z).fderiv]
  ext v
  rw [ContinuousLinearMap.integral_apply hi v]
  let φ := fun y => ψ (y + z)
  have hp : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.add contDiff_const)
  have hu (y : V) (hy : y ∈ frontier K) : f y ∉ tsupport φ := by
    have ht : ContinuousAt (fun t : V => t + z) (f y) := continuousAt_id.add continuousAt_const
    apply notMem_tsupport_iff_eventuallyEq.mpr
    exact ht.eventually (notMem_tsupport_iff_eventuallyEq.mp (he y hy))
  refine Eq.trans ?_ (compact_zero hK hf hc hp v hu)
  apply integral_congr_ae
  filter_upwards with y
  have he' : fderiv ℝ φ (f y) = fderiv ℝ ψ (f y + z) := by
    have h₁ := (hψ.differentiable (by simp) (f y + z)).hasFDerivAt
    simpa [φ,Function.comp_def] using
      (h₁.comp (f y) ((hasFDerivAt_id (𝕜 := ℝ) (f y)).add_const z)).fderiv
  rw [he',smul_apply,smul_eq_mul,mul_comm]

theorem mass_constant {K : Set V} (hK : IsCompact K) {f : V → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) {ψ : V → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    {ε : ℝ} (he : ∀ z ∈ ball 0 ε, ∀ y ∈ frontier K, f y + z ∉ tsupport ψ)
    {z : V} (hz : z ∈ ball 0 ε) : mass K f ψ 0 = mass K f ψ z :=
  isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : V) ε).isPreconnected
    (fun x _ => (derivative_mass hK hf hψ hs x).differentiableAt.differentiableWithinAt)
    (fun _ h => mass_zero hK hf hc hψ hs (he _ h))
    (mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hz))) hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
