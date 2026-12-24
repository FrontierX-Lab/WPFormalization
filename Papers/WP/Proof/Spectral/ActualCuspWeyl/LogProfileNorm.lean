import Papers.WP.Proof.Geometry.ActualUnitCuspCoordinates
import Papers.WP.Proof.Spectral.ActualCuspWeyl.RadialConjugation

/-! Unitary radial multiplication in the genuine cusp measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification WP.Analysis

/-- The log-height factor `exp (t/2)` cancels the exact original Poincaré
density after squaring. The actual period contributes length exactly one. -/
theorem actual_unit_cusp_lintegral_sq_logHeightProfile
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    {f : ℝ → ℂ} (hf : Measurable f) {u : OrbitSurface Γ → ℂ} (hu : Measurable u)
    (hU : ∀ x ∈ Ico (0 : ℝ) 1, ∀ t > (0 : ℝ),
      u (OrbitSurface.projection Γ (P • horizontalCoordinates.symm (x,t))) =
        Real.exp (t / 2) • f t) :
    (∫⁻ q in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1),
        ENNReal.ofReal (‖u q‖ ^ 2) ∂OrbitSurface.area Γ) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (‖f t‖ ^ 2) := by
  let E (a : ℝ × ℝ) := OrbitSurface.projection Γ (P • horizontalCoordinates.symm a)
  let M := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let ρ (a : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a.2))
  let B := Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)
  let V := OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1)
  let F (q : OrbitSurface Γ) := ENNReal.ofReal (‖u q‖ ^ 2)
  have hE : Measurable E := (OrbitSurface.measurable_projection Γ).comp
    ((continuous_const_smul P).comp horizontalCoordinates.symm.continuous).measurable
  have hρ : Measurable ρ := by dsimp [ρ]; fun_prop
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ioi
  have hF : Measurable F := (hu.norm.pow_const 2).ennreal_ofReal
  have hMap : ((M.withDensity ρ).restrict B).map E = (OrbitSurface.area Γ).restrict V :=
    actual_unit_cusp_log_coordinate_area Γ P γ hγ hFrame
  change (∫⁻ q, F q ∂(OrbitSurface.area Γ).restrict V) = _
  rw [← hMap, lintegral_map hF hE]
  change (∫⁻ a in B, (F ∘ E) a ∂M.withDensity ρ) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul M hρ (hF.comp hE) hB]
  calc
    _ = ∫⁻ a in B, ENNReal.ofReal (‖f a.2‖ ^ 2) ∂M := by
      apply setLIntegral_congr_fun hB
      intro a ha
      have hVal : u (E a) = Real.exp (a.2 / 2) • f a.2 := hU a.1 ha.1 a.2 ha.2
      change ENNReal.ofReal (Real.exp (-a.2)) * ENNReal.ofReal (‖u (E a)‖ ^ 2) = _
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hVal, norm_smul, Real.norm_of_nonneg
        (Real.exp_pos _).le, mul_pow, pow_two (Real.exp (a.2 / 2)), ← Real.exp_add]
      rw [show a.2 / 2 + a.2 / 2 = a.2 by ring, ← mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul]
    _ = _ := by
      have hG : Measurable (fun a : ℝ × ℝ => ENNReal.ofReal (‖f a.2‖ ^ 2)) :=
        (hf.norm.pow_const 2).ennreal_ofReal.comp measurable_snd
      change (∫⁻ a : ℝ × ℝ in Ico 0 1 ×ˢ Ioi 0, ENNReal.ofReal (‖f a.2‖ ^ 2)
        ∂(volume : Measure ℝ).prod volume) = _
      rw [setLIntegral_prod _ hG.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_one, mul_one]

end WP.Geometry.HyperbolicCusps
