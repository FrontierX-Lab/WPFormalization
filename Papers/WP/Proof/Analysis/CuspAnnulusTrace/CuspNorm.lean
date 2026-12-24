import Papers.WP.Proof.Analysis.CuspAnnulusTrace.ComplexTrace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspTrace
open Set MeasureTheory
open scoped _root_.Topology

def annulusStart (b:ℝ):ℝ:=-(1/(2*b))

def complexCuspMass (b:ℝ) (f:ℝ→ℂ) (u:ℝ):ℝ:=b^2*‖f u‖^2/(1+b*u)^2

lemma annulus_denominator (b:ℝ) (hb:0<b) (u:ℝ) (hu:u∈Icc (annulusStart b) 0):
    0<1+b*u ∧ 1+b*u ≤ 1 := by
  have hlo:=mul_le_mul_of_nonneg_left hu.1 hb.le
  have he:b*annulusStart b=-(1/2:ℝ):=by unfold annulusStart;field_simp
  rw [he] at hlo
  have hhi:=mul_nonpos_of_nonneg_of_nonpos hb.le hu.2
  constructor <;> linarith

lemma annulus_mass_dominates (b:ℝ) (hb:0<b) (f:ℝ→ℂ) (u:ℝ)
    (hu:u∈Icc (annulusStart b) 0):
    b^2*‖f u‖^2 ≤ complexCuspMass b f u := by
  have hd:=annulus_denominator b hb u hu
  have hs:(1+b*u)^2 ≤ (1:ℝ):=by simpa using pow_le_pow_left₀ hd.1.le hd.2 2
  unfold complexCuspMass
  apply (le_div_iff₀ (sq_pos_of_pos hd.1)).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg b) (sq_nonneg ‖f u‖))

/-- The source trace term is controlled by the TRUE old cusp mass on its
fixed exterior annulus, plus its TRUE radial energy. No trace inequality is
assumed and no angular or global area factor is suppressed. -/
theorem old_cusp_annulus_trace (b:ℝ) (hb:0<b) (f fp:ℝ→ℂ)
    (hf:∀u∈Icc (annulusStart b) 0,HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Icc (annulusStart b) 0)) :
    2*b*‖f 0‖^2 ≤ 8*(∫u in (annulusStart b)..0,complexCuspMass b f u)+
      (∫u in (annulusStart b)..0,‖fp u‖^2) := by
  let a:ℝ:=1/(2*b)
  have ha:0<a:=by dsimp only [a];positivity
  have hstart:annulusStart b=-a:=rfl
  have htrace:=complex_annulus_trace a ha f fp (by simpa only [←hstart] using hf)
    (by simpa only [←hstart] using hfp)
  have hord:annulusStart b ≤ (0:ℝ):=by rw [hstart];linarith
  have hc:ContinuousOn f (Icc (annulusStart b) 0):=
    fun u hu=>(hf u hu).continuousAt.continuousWithinAt
  have hm:ContinuousOn (complexCuspMass b f) (Icc (annulusStart b) 0):=by
    exact (continuousOn_const.mul (hc.norm.pow 2)).div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun u hu=>pow_ne_zero _ (annulus_denominator b hb u hu).1.ne')
  have hi:IntervalIntegrable (fun u=>b^2*‖f u‖^2) volume (annulusStart b) 0:=
    ((hc.norm.pow 2).const_mul (b^2)).intervalIntegrable_of_Icc hord
  have hmass:b^2*(∫u in (annulusStart b)..0,‖f u‖^2) ≤
      ∫u in (annulusStart b)..0,complexCuspMass b f u:=by
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hord hi (hm.intervalIntegrable_of_Icc hord)
      (fun u hu=>annulus_mass_dominates b hb f u hu)
  have ht:=mul_le_mul_of_nonneg_left htrace (show 0 ≤ 2*b by positivity)
  rw [←hstart] at ht
  have ht':2*b*‖f 0‖^2 ≤ 8*b^2*(∫u in (annulusStart b)..0,‖f u‖^2)+
      (∫u in (annulusStart b)..0,‖fp u‖^2):=by
    convert ht using 1
    dsimp only [a]
    field_simp
    ring
  linarith only [ht',hmass]

/-- The C1 actual-density norm component of appO Step2. Weighted cusp L2
integrability is internally proved. The exterior annulus has original metric
and the radial energy is unchanged by conformal regularization. -/
theorem cusp_tail_mass_control (b:ℝ) (hb:0<b) (f fp:ℝ→ℂ)
    (hf:∀u:ℝ,annulusStart b ≤ u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (annulusStart b)))
    (hEnergy:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioi (0:ℝ))) :
    IntegrableOn (complexCuspMass b f) (Ioi (0:ℝ)) ∧
      (∫u in Ioi (0:ℝ),complexCuspMass b f u) ≤
        8*(∫u in (annulusStart b)..0,complexCuspMass b f u)+
        (∫u in (annulusStart b)..0,‖fp u‖^2)+8*(∫u in Ioi (0:ℝ),‖fp u‖^2) := by
  have hstart:annulusStart b ≤ (0:ℝ):=by unfold annulusStart;exact neg_nonpos.mpr (by positivity)
  have h1:=WP.V5.Spectral.CuspHardy.complex_halfline_cusp_hardy b hb f fp
    (fun u hu=>hf u (hstart.trans hu)) (hfp.mono (Ici_subset_Ici.mpr hstart)) hEnergy
  have h2:=old_cusp_annulus_trace b hb f fp (fun u hu=>hf u hu.1)
    (hfp.mono (fun _ hu=>hu.1))
  refine ⟨h1.1,?_⟩
  exact h1.2.trans (add_le_add h2 le_rfl)

end WP.V5.Spectral.CuspTrace
