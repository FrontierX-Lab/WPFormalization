import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

/-! Finite assembly of genuine complex collar energies on ONE actual surface.
No global energy integrability is assumed: the terminal energy is the extended
Dirichlet integral against the original quotient area. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (u : ActualPDE.Surface Γ → ℂ)
variable (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)

def actualCollarImage (A : SL(2, ℝ)) (ell R : ℝ) : Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem complexSurfaceGradientDensity_nonneg (p : OrbitSurface Γ) :
    0 ≤ complexSurfaceGradientDensity Γ u hu p := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  rw [complexSurfaceGradientDensity_projection]
  positivity

omit [IsCancelSMul Γ ℍ] in
theorem measurableSet_actualCollarImage (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell)
    (hinj : InjOn (OrbitSurface.projection Γ) (conjugatedFermiPeriodStrip A ell R)) :
    MeasurableSet (actualCollarImage Γ A ell R) := by
  have hs := (Homeomorph.smul A).measurableEmbedding.measurableSet_image.mpr
    (measurableSet_fermiPeriodStrip ell R hell)
  exact hs.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn hinj

theorem actualCollar_complex_density_integrable (A : SL(2, ℝ)) (ell R : ℝ) :
    IntegrableOn (complexSurfaceGradientDensity Γ u hu) (actualCollarImage Γ A ell R)
      (OrbitSurface.area Γ) := by
  let q : ℝ × ℝ → OrbitSurface Γ :=
    fun p => OrbitSurface.projection Γ (A • fermiPoint p.1 (ell * p.2))
  have hq : Continuous q := (OrbitSurface.continuous_projection Γ).comp
    ((Homeomorph.smul A).continuous.comp (fermiChart.symm.continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))))
  have hi : IntegrableOn (complexSurfaceGradientDensity Γ u hu)
      (q '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) (OrbitSurface.area Γ) :=
    (continuous_complexSurfaceGradientDensity Γ u hu).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).image hq)
  apply hi.mono_set
  rintro _ ⟨z, ⟨w, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  exact ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1, hp.2.2.le⟩⟩, rfl⟩

theorem actual_collar_extended_energy_bound (A : SL(2, ℝ)) (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 < R)
    (hinj : InjOn (OrbitSurface.projection Γ) (conjugatedFermiPeriodStrip A ell R)) :
    ENNReal.ofReal (conductance ell R *
      ‖complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) R -
        complexAngularAverage (complexConjugatedFermiPullback Γ u A ell) (-R)‖ ^ 2) ≤
      ∫⁻ p in actualCollarImage Γ A ell R,
        ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu p) ∂OrbitSurface.area Γ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (actualCollar_complex_density_integrable Γ u hu A ell R)
    (Filter.Eventually.of_forall (complexSurfaceGradientDensity_nonneg Γ u hu))]
  exact ENNReal.ofReal_le_ofReal
    (actual_conjugated_period_strip_complex_energy_bound Γ u hu A ell R hell hR hinj)

/-- The original physical collar energies sum below the SAME actual surface
energy. The inputs are the actual finite geometric arrangement, without a supplied energy bound. -/
theorem finite_actual_neck_energy_bound {ι : Type*} [Fintype ι]
    (A : ι → SL(2, ℝ)) (ell R : ι → ℝ)
    (hell : ∀ i, 0 < ell i) (hR : ∀ i, 0 < R i)
    (hinj : ∀ i, InjOn (OrbitSurface.projection Γ)
      (conjugatedFermiPeriodStrip (A i) (ell i) (R i)))
    (hdisj : Pairwise (fun i j => Disjoint
      (actualCollarImage Γ (A i) (ell i) (R i))
      (actualCollarImage Γ (A j) (ell j) (R j)))) :
    (∑ i, ENNReal.ofReal (conductance (ell i) (R i) *
      ‖complexAngularAverage (complexConjugatedFermiPullback Γ u (A i) (ell i)) (R i) -
        complexAngularAverage (complexConjugatedFermiPullback Γ u (A i) (ell i)) (-R i)‖ ^ 2)) ≤
      ∫⁻ p, ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu p) ∂OrbitSurface.area Γ := by
  classical
  calc
    _ ≤ ∑ i, ∫⁻ p in actualCollarImage Γ (A i) (ell i) (R i),
        ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu p) ∂OrbitSurface.area Γ :=
      Finset.sum_le_sum fun i _ => actual_collar_extended_energy_bound Γ u hu
        (A i) (ell i) (R i) (hell i) (hR i) (hinj i)
    _ = ∫⁻ p in ⋃ i, actualCollarImage Γ (A i) (ell i) (R i),
        ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu p) ∂OrbitSurface.area Γ := by
      rw [lintegral_iUnion (fun i => measurableSet_actualCollarImage Γ (A i)
        (ell i) (R i) (hell i) (hinj i)) hdisj, tsum_fintype]
    _ ≤ _ := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := OrbitSurface.area Γ)
          (f := fun p => ENNReal.ofReal (complexSurfaceGradientDensity Γ u hu p))
          (subset_univ (⋃ i, actualCollarImage Γ (A i) (ell i) (R i))))

end WP.V5.Stage1.FermiCollar
