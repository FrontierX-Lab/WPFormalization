import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.PlaneGradientBridge

/-! Endpoint seams are removed by their actual zero hyperbolic area, before
using injectivity of a genuine collar fundamental strip. Both the integral and
the tested function are on the original actual quotient surface. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

def fermiPeriodStrip (ell R : ℝ) : Set ℍ :=
  (fun p => fermiPoint p.1 (ell * p.2)) '' (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)

private theorem fermi_image_null (ell : ℝ) (hell : 0 < ell)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (hzero : volume s = 0) :
    volume ((fun p => fermiPoint p.1 (ell * p.2)) '' s) = 0 := by
  rw [actual_volume_image_fermi ell hell hs, Measure.restrict_eq_zero.mpr hzero]
  exact lintegral_zero_measure _

theorem physicalCollarSet_ae_eq_periodStrip (ell R : ℝ) (hell : 0 < ell) :
    physicalCollarSet ell R =ᵐ[volume] fermiPeriodStrip ell R := by
  let b : Set (ℝ × ℝ) :=
    (({-R, R} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) ∪ (Icc (-R) R ×ˢ ({1} : Set ℝ))
  have hb : MeasurableSet b := by
    exact (((measurableSet_singleton (-R)).union (measurableSet_singleton R)).prod
      measurableSet_Icc).union (measurableSet_Icc.prod (measurableSet_singleton 1))
  have hb0 : volume b = 0 := by
    apply measure_union_null
    · rw [Measure.volume_eq_prod, Measure.prod_prod,
        ((Set.finite_singleton R).insert (-R)).measure_zero]
      simp
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
  have havoid := measure_eq_zero_iff_ae_notMem.mp (fermi_image_null ell hell b hb hb0)
  filter_upwards [havoid] with z hz
  apply propext
  constructor
  · rintro ⟨p, ⟨hr, ht⟩, rfl⟩
    have hnr : p.1 ∉ ({-R, R} : Set ℝ) := by
      intro hp
      exact hz ⟨p, Or.inl ⟨hp, ht⟩, rfl⟩
    have hnt : p.2 ≠ 1 := by
      intro hp
      exact hz ⟨p, Or.inr ⟨hr, by simpa using hp⟩, rfl⟩
    have hnleft : p.1 ≠ -R := fun hp => hnr (by simp [hp])
    have hnright : p.1 ≠ R := fun hp => hnr (by simp [hp])
    exact ⟨p, ⟨⟨lt_of_le_of_ne hr.1 (Ne.symm hnleft), lt_of_le_of_ne hr.2 hnright⟩,
      ⟨ht.1, lt_of_le_of_ne ht.2 hnt⟩⟩, rfl⟩
  · rintro ⟨p, ⟨hr, ht⟩, rfl⟩
    exact ⟨p, ⟨⟨hr.1.le, hr.2.le⟩, ⟨ht.1, ht.2.le⟩⟩, rfl⟩

theorem measurableSet_fermiPeriodStrip (ell R : ℝ) (hell : 0 < ell) :
    MeasurableSet (fermiPeriodStrip ell R) :=
  (physicalFermiHomeomorph ell (ne_of_gt hell)).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- The physical collar lower bound uses the actual quotient measure, on a
genuinely injective half-open period strip. No impossible closed-seam
injectivity or surrogate surface measure is assumed. -/
theorem actual_period_strip_surface_energy_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hinj : InjOn (OrbitSurface.projection Γ) (fermiPeriodStrip ell R)) :
    conductance ell R *
      (angularAverage (quotientFermiPullback Γ u ell) R -
        angularAverage (quotientFermiPullback Γ u ell) (-R)) ^ 2 ≤
      ∫ p in OrbitSurface.projection Γ '' fermiPeriodStrip ell R,
        surfaceGradientDensity Γ u hu p ∂OrbitSurface.area Γ := by
  have h := actual_surface_lift_collar_energy_bound Γ u
    (actual_plane_lift_contDiffOn Γ u hu) ell R hell hR
  rw [Measure.restrict_congr_set (physicalCollarSet_ae_eq_periodStrip ell R hell)] at h
  have hp := actual_injective_piece_energy_integral Γ u hu
    (measurableSet_fermiPeriodStrip ell R hell) hinj
  apply h.trans
  rw [hp]
  apply le_of_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    rw [← surfaceGradientDensity_projection_eq_plane Γ u hu z,
      surfaceGradientDensity_projection]

end WP.V5.Stage1.FermiCollar
