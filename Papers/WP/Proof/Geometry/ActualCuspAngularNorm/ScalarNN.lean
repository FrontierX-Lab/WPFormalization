import Papers.WP.Proof.Analysis.CuspAnnulusTrace.CuspNorm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspTrace Set MeasureTheory
open scoped ENNReal

/-- The genuine Hardy/outer-annulus estimate in nonnegative integrals.
Finite radial energy is proved in the only nontrivial branch; an infinite
slice is handled by the actual extended inequality, never silently discarded. -/
theorem cusp_tail_nn_mass_control (b:ℝ) (hb:0<b) (f fp:ℝ→ℂ)
    (hf:∀u:ℝ,annulusStart b≤u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (annulusStart b))):
    (∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (complexCuspMass b f u)) ≤
      8*(∫⁻u in Ioc (annulusStart b) 0,ENNReal.ofReal (complexCuspMass b f u))+
      (∫⁻u in Ioc (annulusStart b) 0,ENNReal.ofReal (‖fp u‖^2))+
      8*(∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (‖fp u‖^2)):=by
  by_cases htop:(∫⁻u in Ioi (0:ℝ),ENNReal.ofReal (‖fp u‖^2))=⊤
  · rw [htop]; simp
  have ha:annulusStart b≤(0:ℝ):=by unfold annulusStart;exact neg_nonpos.mpr (by positivity)
  have hfp0:ContinuousOn fp (Ioi (0:ℝ)):=hfp.mono (fun u hu=>ha.trans hu.le)
  have hE:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioi (0:ℝ)):=by
    refine ⟨(hfp0.norm.pow 2).aestronglyMeasurable measurableSet_Ioi,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u=>sq_nonneg ‖fp u‖)).mpr
      (lt_top_iff_ne_top.mpr htop)
  have hc:ContinuousOn f (Icc (annulusStart b) 0):=
    fun u hu=>(hf u hu.1).continuousAt.continuousWithinAt
  have hm:ContinuousOn (complexCuspMass b f) (Icc (annulusStart b) 0):=
    (continuousOn_const.mul (hc.norm.pow 2)).div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun u hu=>pow_ne_zero _ (annulus_denominator b hb u hu).1.ne')
  have hmA:IntegrableOn (complexCuspMass b f) (Ioc (annulusStart b) 0):=
    hm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have heA:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioc (annulusStart b) 0):=
    ((hfp.mono (fun _ hu=>hu.1)).norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmass:∀u:ℝ,0≤complexCuspMass b f u:=by intro u;unfold complexCuspMass;positivity
  have hmo:0≤(∫u in Ioc (annulusStart b) 0,complexCuspMass b f u):=
    integral_nonneg hmass
  have heo:0≤(∫u in Ioc (annulusStart b) 0,‖fp u‖^2):=
    integral_nonneg (fun u=>sq_nonneg _)
  have het:0≤(∫u in Ioi (0:ℝ),‖fp u‖^2):=
    integral_nonneg (fun u=>sq_nonneg _)
  obtain ⟨hM,hbound⟩:=cusp_tail_mass_control b hb f fp hf hfp hE
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le ha] at hbound
  have hh:=ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (by norm_num) hmo) heo) (mul_nonneg (by norm_num) het),
    ENNReal.ofReal_add (mul_nonneg (by norm_num) hmo) heo,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8)] at hh
  rw [ofReal_integral_eq_lintegral_ofReal hM (Filter.Eventually.of_forall hmass),
    ofReal_integral_eq_lintegral_ofReal hmA (Filter.Eventually.of_forall hmass),
    ofReal_integral_eq_lintegral_ofReal heA (Filter.Eventually.of_forall fun u=>sq_nonneg ‖fp u‖),
    ofReal_integral_eq_lintegral_ofReal hE (Filter.Eventually.of_forall fun u=>sq_nonneg ‖fp u‖)] at hh
  simpa only [ENNReal.ofReal_ofNat] using hh

end WP.V5.Spectral.CuspAngularNorm
