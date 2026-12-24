import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneCompactField
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneClamp

/-! A radial moment of the original physical gradient on the quotient. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

def totalWeight : ℝ := ∫ w : ℍ, envelope (dist w UpperHalfPlane.I)

theorem totalWeight_pos : 0 < totalWeight := by
  refine (integral_pos_iff_support_of_nonneg
    (fun q : ℍ => (envelope_pos (dist q UpperHalfPlane.I)).le)
    (area_power_tail UpperHalfPlane.I 7 (by decide))).mpr ?_
  have h : Function.support (fun q : ℍ => envelope (dist q UpperHalfPlane.I)) =
      univ := eq_univ_of_forall (fun _ => (envelope_pos _).ne')
  rw [h]
  exact isOpen_univ.measure_pos volume univ_nonempty

def tailWeight (p q : ℍ) : ℝ := totalWeight⁻¹ * envelope (dist q p)

def tailDensity (p q : ℍ) : ℝ≥0∞ := ENNReal.ofReal (tailWeight p q)

def tailLaw (p : ℍ) : Measure ℍ := volume.withDensity (tailDensity p)

theorem tailWeight_pos (p q : ℍ) : 0 < tailWeight p q :=
  mul_pos (inv_pos.mpr totalWeight_pos) (envelope_pos _)

theorem tailDensity_measurable : Measurable (Function.uncurry tailDensity) := by
  unfold Function.uncurry tailDensity tailWeight envelope
  fun_prop

theorem tailDensity_measurable_at (p : ℍ) : Measurable (tailDensity p) := by
  unfold tailDensity tailWeight envelope
  fun_prop

theorem tailDensity_symm (p q : ℍ) : tailDensity p q = tailDensity q p := by
  simp only [tailDensity,tailWeight,dist_comm p q]

theorem tailDensity_integral (p : ℍ) : (∫⁻ q, tailDensity p q) = 1 := by
  have hi : Integrable (tailWeight p) volume :=
    (area_power_tail p 7 (by decide)).const_mul _
  unfold tailDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun q => (tailWeight_pos p q).le)]
  simp only [tailWeight,integral_const_mul,envelope_integral p]
  change ENNReal.ofReal (totalWeight⁻¹ * totalWeight) = 1
  rw [inv_mul_cancel₀ totalWeight_pos.ne',ENNReal.ofReal_one]

theorem tailLaw_probability (p : ℍ) : IsProbabilityMeasure (tailLaw p) := by
  constructor
  rw [tailLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, tailDensity_integral]

def moment (gx gy : Plane → ℂ) (p : ℍ) : ℝ≥0∞ :=
  ∫⁻ q, tailDensity p q * physicalDensity gx gy q

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem tail_mass (g : ℍ → ℝ≥0∞) (hg : AEMeasurable g volume)
    (hInv : ∀ γ : Γ, ∀ᵐ q : ℍ ∂volume, g (γ • q) = g q) :
    (∫⁻ p in OrbitSurface.fundamentalDomain Γ, ∫⁻ q, tailDensity p q * g q) =
      ∫⁻ q in OrbitSurface.fundamentalDomain Γ, g q := by
  have he := hg.ae_eq_mk
  have hi (γ : Γ) : ∀ᵐ q : ℍ ∂volume, hg.mk g (γ • q) = hg.mk g q := by
    have h := (OrbitSurface.measurePreserving_action Γ γ).quasiMeasurePreserving.ae he
    filter_upwards [h, hInv γ, he] with q h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  have hn (p : ℍ) : (∫⁻ q, tailDensity p q) = 1 := by
    let := tailLaw_probability p
    have hK : (tailLaw p) univ = ∫⁻ q, tailDensity p q := by
      rw [tailLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← hK, measure_univ]
  have hm := density_mass_measurable Γ tailDensity tailDensity_measurable tailDensity_symm
    (fun γ p q => by
      simp only [tailDensity, tailWeight, (OrbitSurface.isometry_action Γ γ).dist_eq])
    hn _ hg.measurable_mk hi
  refine Eq.trans ?_ (hm.trans
    (lintegral_congr_ae (ae_restrict_of_ae he.symm)))
  refine lintegral_congr fun p => lintegral_congr_ae ?_
  filter_upwards [he] with q hq
  rw [hq]

theorem tail_mass_weak_gradient {f : OrbitSurface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ f gx gy) :
    (∫⁻ p in OrbitSurface.fundamentalDomain Γ,
      ∫⁻ q, tailDensity p q * physicalDensity gx gy q) = weakEnergy Γ f := by
  have hi (γ : Γ) : ∀ᵐ q : ℍ ∂volume,
      physicalDensity gx gy (γ • q) = physicalDensity gx gy q := by
    filter_upwards [original_weak_gradient_deck Γ h γ] with q hq
    unfold physicalDensity
    rw [← hq, LinearIsometry.norm_map]
  rw [tail_mass Γ _ (physicalDensity_measurable Γ h) hi, weakEnergy_eq_gradientEnergy Γ h]
  apply lintegral_congr
  intro p
  rw [physicalDensity, norm_normalizedWeakGradient_sq]
  rfl

end WP.V5.Spectral.PlanarCutoffs.TimeOne
