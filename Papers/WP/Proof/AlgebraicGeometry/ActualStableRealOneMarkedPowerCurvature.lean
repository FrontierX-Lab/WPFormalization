import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedGauge

/-! Curvature of a normalized power metric in the complex coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


theorem powerConnection_smooth (m : ℕ) :
    ContDiff ℝ ∞ (cotangentPowerConnection m) := by
  let p (z : ℂ) := z ^ m
  have hp : ContDiff ℝ ∞ p := contDiff_id.pow m
  have ht : ContDiffOn ℝ ∞ (fderiv ℝ p) Set.univ :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hp.contDiffOn).2
  have hc := contDiffOn_alternating_pullback (connectionForm ∘ p) (fderiv ℝ p)
    (connectionForm_contDiff.comp hp).contDiffOn ht
  have hs : ContDiffOn ℝ ∞ (fun _ : ℂ => (1 / 12 : ℝ)) Set.univ := contDiffOn_const
  exact contDiffOn_univ.mp (hs.smul hc)

theorem chartMetric_curvature (b : Bool) (x : Model 1) (v : Fin 2 → Model 1)
    (hv : coord ∘ v = ![1, Complex.I]) :
    realLineChernForm (Hermitian.form (chartMetric b)) x v =
      normalizedCotangentPowerDensity (if b then 2 else 3) (x 0) := by
  let m : ℕ := if b then 2 else 3
  have hd := (powerConnection_smooth m).differentiable (by simp) (coord x)
  have ht : ContDiffAt ℝ 2 coord x := coord.contDiff.contDiffAt
  have hp := extDeriv_pullback hd ht (by simp)
  have h : Hermitian.form (chartMetric b) = fun y =>
      (cotangentPowerConnection m (coord y)).compContinuousLinearMap
        (fderiv ℝ coord y) := by
    funext y
    rw [coord.hasFDerivAt.fderiv]
    exact chartMetric_form b y
  change realChernCoefficient (extDeriv (Hermitian.form (chartMetric b)) x v) = _
  rw [h, hp, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    coord.hasFDerivAt.fderiv, hv, realChernCoefficient_apply]
  exact cotangentPowerConnection_curvature m (coord x)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
