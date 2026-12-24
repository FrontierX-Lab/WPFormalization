import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenMass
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


theorem positive_mass {K : Set E} (hK : IsCompact K) {x : E} (hx : K ∈ 𝓝 x)
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hd : ∀ y ∈ K, 0 ≤ (fderiv ℝ f y).det)
    (hs : ∃ᶠ y in 𝓝 x, (fderiv ℝ f y).det ≠ 0) (ψ : ContDiffBump (f x)) :
    0 < mass K f ψ 0 := by
  let F (y : E) := ψ (f y) * (fderiv ℝ f y).det
  have hj := continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  have hc : Continuous F := (ψ.continuous.comp hf.continuous).mul hj
  have hi : IntegrableOn F K volume := hc.continuousOn.integrableOn_compact hK
  have hn : 0 ≤ᵐ[volume.restrict K] F := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact mul_nonneg ψ.nonneg (hd y hy)
  have hp : ∀ᶠ y in 𝓝 x, 0 < ψ (f y) :=
    (hf.continuous.tendsto x).eventually
      ((isOpen_ball.eventually_mem (mem_ball_self ψ.rOut_pos)).mono
        fun _ h => ψ.pos_of_mem_ball h)
  obtain ⟨y,hy,hψ,hy'⟩ := (hs.and_eventually
    (hp.and (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr hx)))).exists
  have he : F y ≠ 0 := mul_ne_zero hψ.ne' hy
  simp only [mass,add_zero]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  exact volume.measure_pos_of_mem_nhds
    (inter_mem (hc.continuousAt.eventually_ne he) (mem_interior_iff_mem_nhds.mp hy'))

theorem mass_vanish {K : Set E} {f : E → E} {z p : E}
    (ψ : ContDiffBump p) (he : ∀ y ∈ K, f y + z ∉ closedBall p ψ.rOut) :
    mass K f ψ z = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [ψ.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr (he y hy))),zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
