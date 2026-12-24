import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeResidualIntegrability
/-! All actual initial profile integrals differ from log(1+R) by one
constant, obtained from the integrable literal residual. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma reciprocal_initial_integral (R:ℝ) (hR:0 ≤ R) :
    (∫y:ℝ in Icc 0 R,(1+y)⁻¹)=log (1+R) := by
  have hcont : ContinuousOn (fun y:ℝ => (1+y)⁻¹) (Icc 0 R) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun y hy => by change 1+y≠0;linarith [hy.1])
  have hInt : IntervalIntegrable (fun y:ℝ => (1+y)⁻¹) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr hcont.integrableOn_Icc
  have hD : ∀y∈uIcc (0:ℝ) R,HasDerivAt (fun y:ℝ => log (1+y)) ((1+y)⁻¹) y := by
    intro y hy
    rw [uIcc_of_le hR] at hy
    simpa only [Pi.add_apply,id_eq,zero_add,one_div] using
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).log (by change 1+y≠0;linarith [hy.1])
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt]
  simp only [add_zero,log_one,sub_zero]

lemma actual_edge_initial_integral_bound :
    ∃ E:ℝ,0 < E ∧ ∀R:ℝ,0 ≤ R → |(∫y:ℝ in Icc 0 R,edgeProfile y)-log (1+R)| ≤ E := by
  let f : ℝ→ℝ := fun y => edgeProfile y-(1+y)⁻¹
  have hfi : IntegrableOn f (Ici 0) := actual_edge_residual_integrable
  let E := (∫y:ℝ in Ici 0,‖f y‖)+1
  have hEn : (0:ℝ) ≤ (∫y:ℝ in Ici 0,‖f y‖) := integral_nonneg (fun y => norm_nonneg (f y))
  have hE : 0 < E := by change 0 < (∫y:ℝ in Ici 0,‖f y‖)+1;linarith
  refine ⟨E,hE,?_⟩
  intro R hR
  have hProfile : IntegrableOn edgeProfile (Icc 0 R) :=
    (edgeProfile_continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc
  have hReciprocal : IntegrableOn (fun y:ℝ => (1+y)⁻¹) (Icc 0 R) :=
    ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy => by change 1+y≠0;linarith [hy.1])).integrableOn_Icc
  have hIdentity : (∫y:ℝ in Icc 0 R,edgeProfile y)-log (1+R)=∫y:ℝ in Icc 0 R,f y := by
    rw [←reciprocal_initial_integral R hR,←integral_sub hProfile hReciprocal]
  rw [hIdentity,←Real.norm_eq_abs]
  calc
    _ ≤ ∫y:ℝ in Icc 0 R,‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫y:ℝ in Ici 0,‖f y‖ := setIntegral_mono_set hfi.norm
      (Eventually.of_forall (fun y => norm_nonneg (f y)))
      (Eventually.of_forall (fun _ hy => hy.1))
    _ ≤ E := by change (∫y:ℝ in Ici 0,‖f y‖) ≤ (∫y:ℝ in Ici 0,‖f y‖)+1;linarith

end WP.V5.Spectral.HeckeScalarProof
