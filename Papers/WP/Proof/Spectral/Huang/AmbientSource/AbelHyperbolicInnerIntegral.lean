import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelBetaIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Set MeasureTheory

private theorem cosh_image_positive_Ioo (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh '' Ioo a b = Ioo (Real.cosh a) (Real.cosh b) := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨Real.cosh_strictMonoOn ha (ha.trans hr.1.le) hr.1,
      Real.cosh_strictMonoOn (ha.trans hr.1.le) (ha.trans (hr.1.trans hr.2).le) hr.2⟩
  · intro hx
    have hx0 : 1 ≤ x := (Real.one_le_cosh a).trans hx.1.le
    let r := Real.arcosh x
    have hr0 : 0 ≤ r := Real.arcosh_nonneg hx0
    have hr : Real.cosh r = x := Real.cosh_arcosh hx0
    refine ⟨r,⟨?_,?_⟩,hr⟩
    · apply (Real.cosh_strictMonoOn.lt_iff_lt ha hr0).mp
      rw [hr]
      exact hx.1
    · apply (Real.cosh_strictMonoOn.lt_iff_lt hr0 hb).mp
      rw [hr]
      exact hx.2

/-- The exact inner integral in the double Abel transform. The Jacobian
`sinh ρ` comes from the original distance variable. -/
theorem integral_cosh_abel_inner (u t : ℝ) (hu : 0 ≤ u) (hut : u < t) :
    let f := fun ρ : ℝ => Real.sinh ρ *
      (Real.sqrt (Real.cosh ρ-Real.cosh u) * Real.sqrt (Real.cosh t-Real.cosh ρ))⁻¹
    (∫ ρ in Ioo u t, f ρ) = Real.pi ∧ IntegrableOn f (Ioo u t) := by
  dsimp only
  let F := fun x : ℝ =>
    (Real.sqrt (x-Real.cosh u) * Real.sqrt (Real.cosh t-x))⁻¹
  have hct : Real.cosh u < Real.cosh t := Real.cosh_strictMonoOn hu (hu.trans hut.le) hut
  have hEq := integral_image_eq_integral_abs_deriv_smul (f := Real.cosh) (f' := Real.sinh)
    (s := Ioo u t) measurableSet_Ioo (fun x _ => (Real.hasDerivAt_cosh x).hasDerivWithinAt)
    (Real.cosh_strictMonoOn.injOn.mono (fun _ hx => hu.trans hx.1.le)) F
  rw [cosh_image_positive_Ioo u t hu (hu.trans hut.le)] at hEq
  have hF : (∫ ρ in Ioo u t, Real.sinh ρ * F (Real.cosh ρ)) = Real.pi := by
    calc
      _ = ∫ ρ in Ioo u t, |Real.sinh ρ| • F (Real.cosh ρ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro ρ hρ
        change Real.sinh ρ * F (Real.cosh ρ) = |Real.sinh ρ| • F (Real.cosh ρ)
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (hu.trans hρ.1.le)),smul_eq_mul]
      _ = ∫ x in Ioo (Real.cosh u) (Real.cosh t), F x := hEq.symm
      _ = _ := (integral_linear_abel_inner _ _ hct).1
  refine ⟨hF,?_⟩
  by_contra h
  rw [integral_undef h] at hF
  exact Real.pi_ne_zero hF.symm

end WP.V5.AmbientSpectral
