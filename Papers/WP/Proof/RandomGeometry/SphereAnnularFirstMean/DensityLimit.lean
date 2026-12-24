import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Regularity

/-! Actual scalar density L1 convergence, independent of the eventual
bounded Borel test. Physical length and its single Jacobian are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
universe u v
namespace WP.V5.Stage1.SphereMean
open WP.External
variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- Actual critical density measurability is derived from the actual
finite-volume densities and their proved pointwise limit. -/
theorem criticalSimpleDensity_aestronglyMeasurable (R:ℝ)(hR:0 ≤ R):
    AEStronglyMeasurable (criticalSimpleDensity G) (volume.restrict (Icc (0:ℝ) R)):=by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(sphereSimpleDensity_continuousOn G n R).aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  exact sphereSimpleDensity_tendsto G R hR L hL

/-- One scalar L1 error tends to zero, before choosing ANY bounded Borel
waist test. This is a genuine DCT on the original physical interval. -/
theorem sphere_density_jacobian_L1_tendsto (R:ℝ)(hR:0 ≤ R):
    Tendsto (fun n:ℕ=>∫L in Icc (0:ℝ) R,
      |sphereSimpleDensity G n L-criticalSimpleDensity G L| * L) atTop (𝓝 (0:ℝ)):=by
  obtain ⟨C,hC,N,hN⟩:=sphereSimpleDensity_uniform_box_bound G R hR
  have hlimB(L:ℝ)(hL:L∈Icc (0:ℝ) R):|criticalSimpleDensity G L| ≤ C:=by
    apply le_of_tendsto (sphereSimpleDensity_tendsto G R hR L hL).abs
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN n hn L hL
  have hm:∀ᶠn:ℕ in atTop,AEStronglyMeasurable
      (fun L:ℝ=>|sphereSimpleDensity G n L-criticalSimpleDensity G L| * L)
      (volume.restrict (Icc (0:ℝ) R)):=by
    exact Eventually.of_forall fun n=>
      (((sphereSimpleDensity_continuousOn G n R).aestronglyMeasurable measurableSet_Icc).sub
        (criticalSimpleDensity_aestronglyMeasurable G R hR)).norm.mul
          (measurable_id.aestronglyMeasurable)
  have hb:∀ᶠn:ℕ in atTop,∀ᵐL:ℝ∂volume.restrict (Icc (0:ℝ) R),
      ‖|sphereSimpleDensity G n L-criticalSimpleDensity G L| * L‖ ≤ 2*C*R:=by
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
    rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg hL.1]
    exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hN n hn L hL,hlimB L hL])) hL.1).trans
      (mul_le_mul_of_nonneg_left hL.2 (by positivity))
  have ht:=tendsto_integral_filter_of_dominated_convergence (fun _:ℝ=>2*C*R) hm hb
    (integrable_const (2*C*R)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      have hh:=((sphereSimpleDensity_tendsto G R hR L hL).sub_const (criticalSimpleDensity G L)).abs.mul_const L
      simpa only [sub_self,abs_zero,zero_mul] using hh)
  simpa only [integral_zero] using ht

end WP.V5.Stage1.SphereMean
