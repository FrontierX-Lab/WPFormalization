import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneIntegral
import Papers.WP.Proof.Geometry.ActualCuspCutoff.HeatFlowInterpolation

/-! The symmetric Markov transition from the time-one radial integral. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel

def weightConstant : ℝ := 2 * Real.exp 81 * ∫ w in Ioi (0 : ℝ), (1 + w ^ 2)⁻¹

theorem profile_bound {x : ℝ} (hx : 1 ≤ x) :
    ‖profile x‖ ≤ weightConstant * (x ^ 8)⁻¹ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (profile_pos hx).le]
  have h := integral_mono (integrable_integrand hx)
    (integrable_inv_one_add_sq.integrableOn.const_mul (Real.exp 81 * (x ^ 8)⁻¹))
    (fun w => (le_abs_self _).trans (integrand_bound hx w))
  unfold profile weightConstant
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  rw [integral_const_mul]
  ring

theorem profile_integrable (p : ℍ) :
    Integrable (fun q : ℍ => profile (Real.cosh (dist q p))) volume := by
  apply Integrable.mono' ((area_power_tail p 8 (by decide)).const_mul weightConstant)
  · exact (measurable_profile.comp
      (by fun_prop : Measurable (fun q : ℍ => Real.cosh (dist q p)))).aestronglyMeasurable
  · exact Eventually.of_forall (fun _ => profile_bound (Real.one_le_cosh _))

def mass : ℝ := ∫ q : ℍ, profile (Real.cosh (dist q UpperHalfPlane.I))

theorem integral_profile (p : ℍ) :
    (∫ q : ℍ, profile (Real.cosh (dist q p))) = mass := by
  have he (z : ℍ) : (∫ q : ℍ, profile (Real.cosh (dist q z))) =
      ∫ x, profile x ∂(ENNReal.ofReal (2 * π) • (volume.restrict (Ici (1 : ℝ)))) := by
    rw [← area_coordinate z, integral_map (by fun_prop) measurable_profile.aestronglyMeasurable]
  exact (he p).trans (he UpperHalfPlane.I).symm

theorem mass_pos : 0 < mass := by
  refine (integral_pos_iff_support_of_nonneg
    (fun q : ℍ => (profile_pos (Real.one_le_cosh (dist q UpperHalfPlane.I))).le)
    (profile_integrable UpperHalfPlane.I)).mpr ?_
  have h : Function.support (fun q : ℍ => profile (Real.cosh (dist q UpperHalfPlane.I))) =
      univ := eq_univ_of_forall (fun _ => (profile_pos (Real.one_le_cosh _)).ne')
  rw [h]
  exact isOpen_univ.measure_pos volume univ_nonempty

def kernel (p q : ℍ) : ℝ := mass⁻¹ * profile (Real.cosh (dist q p))

def density (p q : ℍ) : ℝ≥0∞ := ENNReal.ofReal (kernel p q)

def transition (p : ℍ) : Measure ℍ := volume.withDensity (density p)

theorem kernel_pos (p q : ℍ) : 0 < kernel p q :=
  mul_pos (inv_pos.mpr mass_pos) (profile_pos (Real.one_le_cosh _))

theorem kernel_integrable (p : ℍ) : Integrable (kernel p) volume :=
  (profile_integrable p).const_mul _

theorem kernel_integral (p : ℍ) : (∫ q, kernel p q) = 1 := by
  unfold kernel
  rw [integral_const_mul, integral_profile, inv_mul_cancel₀ mass_pos.ne']

theorem kernel_measurable : Measurable (Function.uncurry kernel) :=
  measurable_const.mul (measurable_profile.comp
    (by fun_prop : Measurable (fun a : ℍ × ℍ => Real.cosh (dist a.2 a.1))))

theorem density_measurable : Measurable (Function.uncurry density) :=
  kernel_measurable.ennreal_ofReal

theorem invariant (A : SL(2, ℝ)) (p q : ℍ) : density (A • p) (A • q) = density p q := by
  simp only [density, kernel, (isometry_smul ℍ A).dist_eq]

theorem probability (p : ℍ) : IsProbabilityMeasure (transition p) := by
  constructor
  rw [transition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ q, ENNReal.ofReal (kernel p q)) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable p)
    (Eventually.of_forall fun q => (kernel_pos p q).le), kernel_integral, ENNReal.ofReal_one]

theorem density_measurable_at (p : ℍ) : Measurable (density p) := by
  unfold density kernel
  apply Measurable.ennreal_ofReal
  apply measurable_const.mul
  exact measurable_profile.comp (by fun_prop : Measurable (fun q : ℍ => Real.cosh (dist q p)))

theorem transport (A : SL(2, ℝ)) (p : ℍ) :
    transition (A • p) = (transition p).map (fun q => A • q) := by
  have h : MeasurePreserving (fun q : ℍ => A • q) volume volume :=
    OrbitSurface.measurePreserving_action (⊤ : Subgroup SL(2, ℝ)) ⟨A,trivial⟩
  have hm := density_measurable_at (A • p)
  ext s hs
  rw [Measure.map_apply h.measurable hs, transition, transition, withDensity_apply _ hs,
    withDensity_apply _ (h.measurable hs), ← h.setLIntegral_comp_preimage hs hm]
  simp only [invariant]

theorem symmetric_transition : SymmetricPlaneTransition transition density := by
  refine ⟨probability,transport,density_measurable,fun _ => rfl,?_,invariant⟩
  intro p q
  simp only [density, kernel, dist_comm p q]

end WP.V5.Spectral.PlanarCutoffs.TimeOne
