import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneLipschitz

/-! Uniform time-one smoothing for the actual original quotient. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel

def bound : ℝ := mass⁻¹ * (2 * weightConstant)

theorem weightConstant_nonneg : 0 ≤ weightConstant := by
  unfold weightConstant
  exact mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))

theorem bound_nonneg : 0 ≤ bound :=
  mul_nonneg (inv_nonneg.mpr mass_pos.le) (mul_nonneg (by norm_num) weightConstant_nonneg)

theorem kernel_difference (p q w : ℍ) :
    ‖kernel p w - kernel q w‖ ≤
      bound * dist p q * (envelope (dist w p) + envelope (dist w q)) := by
  unfold kernel
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr mass_pos.le)]
  have he := profile_lipschitz (dist_nonneg (x := w) (y := p)) (dist_nonneg (x := w) (y := q))
  have hd : ‖dist w p - dist w q‖ ≤ dist p q := by
    rw [← dist_eq_norm]
    exact dist_dist_dist_le_right w p q
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr mass_pos.le)).trans
  unfold bound
  have hw := weightConstant_nonneg
  have hm := mass_pos
  have hp := envelope_pos (dist w p)
  have hq := envelope_pos (dist w q)
  calc
    _ ≤ mass⁻¹ * (2 * weightConstant * (envelope (dist w p) + envelope (dist w q)) *
        dist p q) := by gcongr
    _ = _ := by ring

def average (f : ℍ → ℝ) (p : ℍ) : ℝ := ∫ w, kernel p w * f w

theorem average_integrable (p : ℍ) {f : ℍ → ℝ} (hf : Measurable f)
    (h : ∀ w, f w ∈ Icc (0 : ℝ) 1) : Integrable (fun w => kernel p w * f w) volume := by
  refine (kernel_integrable p).mono'
    ((kernel_integrable p).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun w => ?_
  rw [norm_mul, Real.norm_of_nonneg (kernel_pos p w).le, Real.norm_of_nonneg (h w).1]
  exact mul_le_of_le_one_right (kernel_pos p w).le (h w).2

def lipschitzValue : NNReal := ⟨bound * (2 * ∫ w : ℍ, envelope (dist w UpperHalfPlane.I)),
  mul_nonneg bound_nonneg (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => (envelope_pos _).le))⟩

theorem average_lipschitz {f : ℍ → ℝ} (hf : Measurable f) (h : ∀ w, f w ∈ Icc (0 : ℝ) 1) :
    LipschitzWith lipschitzValue (average f) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, average, average, ← integral_sub
    (average_integrable p hf h) (average_integrable q hf h)]
  have hi (p : ℍ) : Integrable (fun w => envelope (dist w p)) volume :=
    area_power_tail p 7 (by decide)
  refine (norm_integral_le_of_norm_le
    (((hi p).add (hi q)).const_mul (bound * dist p q)) ?_).trans_eq ?_
  · refine Eventually.of_forall fun w => ?_
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (h w).1]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h w).2).trans (kernel_difference p q w)
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hi p) (hi q), envelope_integral p, envelope_integral q]
    change _ = bound * (2 * ∫ w : ℍ, envelope (dist w UpperHalfPlane.I)) * dist p q
    ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

omit [DiscreteTopology Γ] in
theorem output_lift (f : OrbitSurface Γ → ℝ) (hm : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (p : ℍ) :
    oldQuotientHeatOutput Γ transition f (OrbitSurface.projection Γ p) =
      average (f ∘ OrbitSurface.projection Γ) p := by
  have hk := density_measurable_at p
  have hπ := OrbitSurface.measurable_projection Γ
  unfold oldQuotientHeatOutput average
  simp only [Function.comp_apply]
  rw [old_quotient_heat_kernel_projection Γ transition transport,
    lintegral_map hm.ennreal_ofReal hπ, transition,
    lintegral_withDensity_eq_lintegral_mul volume hk
      (g := fun a => ENNReal.ofReal (f (OrbitSurface.projection Γ a)))
      ((hm.comp hπ).ennreal_ofReal)]
  symm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => mul_nonneg (kernel_pos p w).le (hf _).1)
    ((kernel_integrable p).aestronglyMeasurable.mul (hm.comp hπ).aestronglyMeasurable)]
  simp only [Pi.mul_apply, density, ENNReal.ofReal_mul (kernel_pos p _).le]

theorem quotient_lipschitz (f : OrbitSurface Γ → ℝ) (hm : Measurable f)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    LipschitzWith lipschitzValue (oldQuotientHeatOutput Γ transition f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨p,rfl⟩ := OrbitSurface.projection_surjective Γ x
  obtain ⟨q,rfl⟩ := OrbitSurface.projection_surjective Γ y
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq Γ p q
  rw [hg, ← OrbitSurface.projection_smul Γ g q, output_lift Γ f hm hf, output_lift Γ f hm hf]
  exact (average_lipschitz (hm.comp (OrbitSurface.measurable_projection Γ))
    (fun z => hf _)).dist_le_mul p (g • q)

end WP.V5.Spectral.PlanarCutoffs.TimeOne
