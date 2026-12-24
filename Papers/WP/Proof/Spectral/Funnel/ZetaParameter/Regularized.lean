import Papers.WP.Proof.Spectral.Funnel.ZetaParameter.Derivatives

/-! Actual dslope and regularized-error parameter measurability, including
the true value at the moving spectral point. No Borel/result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ZetaParameter
open WP.V5.Spectral ModelZeta
open WP.V5.Task2.CriticalMoving.Next
open Set Complex MeasureTheory

lemma actual_regularized_zeta_joint_measurable (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) :
    Measurable (fun p : Waist × RightPlane => regularizedZeta (Z p.1) p.1.val p.2.val) := by
  classical
  let b : Waist → RightPlane := fun s => ⟨modelExponent s.val, actual_model_exponent_gt_half s⟩
  have hb : Measurable b := model_exponent_complex_continuous.measurable.subtype_mk
  have hz : Measurable (fun p : Waist × RightPlane => p.2.val) := measurable_snd.subtype_val
  have hdelta : Measurable (fun p : Waist × RightPlane => (modelExponent p.1.val : ℂ)) :=
    model_exponent_complex_continuous.measurable.comp measurable_fst
  have hj := actual_zeta_joint_measurable Z hZ
  have hpoint : Measurable (fun s : Waist => Z s (modelExponent s.val)) :=
    hj.comp (measurable_id.prodMk hb)
  have hder := actual_zeta_derivative_exponent_measurable Z hZ
  have hds : Measurable (fun p : Waist × RightPlane =>
      dslope (Z p.1) (modelExponent p.1.val : ℂ) p.2.val) := by
    have hh : Measurable (fun p : Waist × RightPlane =>
        if p.2.val = (modelExponent p.1.val : ℂ) then deriv (Z p.1) (modelExponent p.1.val)
        else (Z p.1 p.2.val - Z p.1 (modelExponent p.1.val)) /
          (p.2.val - (modelExponent p.1.val : ℂ))) :=
      Measurable.ite (measurableSet_eq_fun hz hdelta)
      (hder.comp measurable_fst)
      ((hj.sub (hpoint.comp measurable_fst)).div (hz.sub hdelta))
    convert hh using 1
    funext p
    by_cases he : p.2.val = (modelExponent p.1.val : ℂ)
    · rw [ite_eq_left he, he, dslope_same]
    · rw [ite_eq_right he, dslope_of_ne _ he, slope_def_field]
  change Measurable (fun p : Waist × RightPlane =>
    dslope (Z p.1) (modelExponent p.1.val : ℂ) p.2.val /
      (waistFactor p.1.val p.2.val * (p.2.val - (1 - (modelExponent p.1.val : ℂ)))))
  exact hds.div (waist_factor_joint_measurable.mul (hz.sub (measurable_const.sub hdelta)))

/-- The ORIGINAL actual regularized error is genuinely Borel in physical
waist for every spectral point, including that waist's moving pole. -/
theorem actual_regularized_error_waist_measurable (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (z : RightPlane) :
    Measurable (fun s : Waist => regularizedError (Z s) s.val z.val) := by
  let f : Waist → ℂ → ℂ := fun s q => regularizedZeta (Z s) s.val q
  have hj := actual_regularized_zeta_joint_measurable Z hZ
  have hd (s : Waist) (q : RightPlane) : DifferentiableAt ℂ (f s) q.val :=
    ((regularized_zeta_differentiableOn (Z s) s.val s.property (actual_model_exponent_gt_half s)
      (hZ s).1) q.val q.property).differentiableAt
        ((rightHalfPlane_isOpen (1 / 2)).mem_nhds q.property)
  have hder := derivative_at_parameter_measurable f hj hd (fun _ => z) measurable_const
  have hvalue := hj.comp (measurable_id.prodMk (show Measurable (fun _ : Waist => z) from measurable_const))
  change Measurable (fun s : Waist => deriv (f s) z.val / f s z.val)
  exact hder.div hvalue

/-- Zero extension is only a Lebesgue-integrand convention outside the
physical s>0 domain; it asserts no geometric pinched E_0 value. -/
theorem actual_error_positive_extension_measurable (Z : Waist → ℂ → ℂ)
    (hZ : ActualZetaContinuation Z) (z : RightPlane) :
    Measurable (fun s : ℝ => if hs : 0 < s then regularizedError (Z ⟨s, hs⟩) s z.val else 0) := by
  classical
  exact (actual_regularized_error_waist_measurable Z hZ z).dite (s := Ioi (0 : ℝ))
    (g := fun _ : {s : ℝ // s ∈ (Ioi (0 : ℝ))ᶜ} => (0 : ℂ)) measurable_const measurableSet_Ioi

end WP.V5.Spectral.ZetaParameter
