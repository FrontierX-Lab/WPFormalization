import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.PeriodicWeakRepresentatives
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.ActualH1AngularTrace

/-! No pointwise periodicity of the ORIGINAL weak derivative representatives
is assumed. It is produced up to a.e. equality, and the final bound retains
the ORIGINAL physical Dirichlet integral exactly. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem original_weak_gradient_periodic_H1_trace (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (u gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder R (R + 1)) u gx gy)
    (hp : cylinderPeriodic u) (hu : MemLp u 2 (cylinderMeasure R (R + 1)))
    (hx : MemLp gx 2 (cylinderMeasure R (R + 1)))
    (hy : MemLp gy 2 (cylinderMeasure R (R + 1))) :
    ∃ qL qR : ℝ → ℂ,
      hasCylinderH1Traces R (R + 1) u (cylinderWeakPeriodization gx)
        (cylinderWeakPeriodization gy) qL qR ∧
      (cylinderWeakPeriodization gx =ᵐ[volume.restrict (openCylinder R (R + 1))] gx) ∧
      (cylinderWeakPeriodization gy =ᵐ[volume.restrict (openCylinder R (R + 1))] gy) ∧
      (ell * Real.cosh R) * ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2 ≤
        2 * ((∫ p, ell * Real.cosh p.1 * ‖u p‖ ^ 2 ∂cylinderMeasure R (R + 1)) +
          ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure R (R + 1)) := by
  obtain ⟨hwP, hpx, hpy, hax, hay, hxP, hyP⟩ :=
    periodic_weak_H1_representatives R (R + 1) u gx gy hw hp hx hy
  obtain ⟨qL, qR, ht, hb⟩ := actual_periodic_weak_H1_endpoint_mean ell R hell hR u
    (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy) hwP hp hpx hpy hu hxP hyP
  have hD : cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) =ᵐ[cylinderMeasure R (R + 1)]
      cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [cylinder_strip_ae_on_cell hax, cylinder_strip_ae_on_cell hay] with p hxp hyp
    simp only [cylinderWeakPhysicalDensity, hxp, hyp]
  rw [integral_congr_ae hD] at hb
  exact ⟨qL, qR, ht, hax, hay, hb⟩

end WP.V5.Stage1.FermiCollar
