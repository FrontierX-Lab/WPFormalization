import Papers.WP.Proof.Geometry.ActualCuspDisk.Density

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDisk

/-- Choosing the fixed cusp horocycle small, as in the source, makes the
new disk metric no larger than the original cusp metric INSIDE the disk.
The metric is equal to the old one in the whole exterior buffer. -/
lemma density_le_old {b u:ℝ} (hb:0<b) (hbpi:b≤2*Real.pi) (hu:0≤u):
    density b u≤b/(1+b*u):=by
  have hp:0<1+b*u:=by positivity
  have hl:Real.log (1+b*u)≤2*Real.pi*u:=by
    have hh:=Real.log_le_sub_one_of_pos hp
    have hh2:=mul_le_mul_of_nonneg_right hbpi hu
    linarith
  have ht:0≤transition u:=Real.smoothTransition.nonneg _
  have hd:logDensity b u≤Real.log b-Real.log (1+b*u):=by
    unfold logDensity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hl)]
  calc
    density b u≤Real.exp (Real.log b-Real.log (1+b*u)):=Real.exp_le_exp.mpr hd
    _=b/(1+b*u):=by rw [Real.exp_sub,Real.exp_log hb,Real.exp_log hp]

lemma density_square_le_old {b u:ℝ} (hb:0<b) (hbpi:b≤2*Real.pi) (hu:0≤u):
    (density b u)^2≤b^2/(1+b*u)^2:=by
  have hh:=density_le_old hb hbpi hu
  have hn:0≤density b u:=(density_positive b u).le
  have hp:0≤b/(1+b*u):=by positivity
  calc
    _≤(b/(1+b*u))^2:=sq_le_sq₀ hn hp |>.mpr hh
    _=_:=by rw [div_pow]

/-- Angular and radial Dirichlet energy density is exactly unchanged by
the literal conformal factor; no weak-energy/form identity is assumed. -/
lemma conformal_energy_cancellation (b u dr dt:ℝ):
    ((dr^2+dt^2)/(density b u)^2)*(density b u)^2=dr^2+dt^2:=by
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (density_positive b u).ne')

end WP.V5.Spectral.CuspDisk
