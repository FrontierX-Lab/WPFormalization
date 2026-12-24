import Papers.WP.Proof.Geometry.ActualCollarGeometry.IsothermalMetric
import Papers.WP.Proof.Geometry.ActualCollarGeometry.ProfileCurvature
import Papers.WP.Proof.Geometry.ActualCollarGeometry.ConformalWeight

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation Set Filter
open scoped Topology

lemma isothermal_old_hasDerivAt (ell t:ℝ)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    HasDerivAt (isothermalOldDensity ell)
      ((isothermalOldDensity ell t)^2*Real.sin (ell*t)) t:=by
  have hc:Real.cos (ell*t)≠0:=(Real.cos_pos_of_mem_Ioo ht).ne'
  have hcos:HasDerivAt (fun u:ℝ=>Real.cos (ell*u)) (-Real.sin (ell*t)*ell) t:=
    (Real.hasDerivAt_cos _).comp t (by
      simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul ell)
  have hd:HasDerivAt (fun u:ℝ=>ell/Real.cos (ell*u))
      ((0*Real.cos (ell*t)-ell*(-Real.sin (ell*t)*ell))/(Real.cos (ell*t))^2) t:=
    (hasDerivAt_const t ell).div hcos hc
  have hv:(0*Real.cos (ell*t)-ell*(-Real.sin (ell*t)*ell))/(Real.cos (ell*t))^2=
      (isothermalOldDensity ell t)^2*Real.sin (ell*t):=by
    unfold isothermalOldDensity
    field_simp
    ring
  rw [hv] at hd
  exact hd

lemma isothermal_old_second_jet (ell t:ℝ)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    HasDerivAt (fun u:ℝ=>(isothermalOldDensity ell u)^2*Real.sin (ell*u))
      ((isothermalOldDensity ell t)^3*(1+(Real.sin (ell*t))^2)) t:=by
  have hc:Real.cos (ell*t)≠0:=(Real.cos_pos_of_mem_Ioo ht).ne'
  have hs:HasDerivAt (fun u:ℝ=>Real.sin (ell*u)) (Real.cos (ell*t)*ell) t:=
    (Real.hasDerivAt_sin _).comp t (by
      simpa only [mul_one,id_eq] using (hasDerivAt_id t).const_mul ell)
  have hd:=((isothermal_old_hasDerivAt ell t ht).pow 2).mul hs
  have hv:2*(isothermalOldDensity ell t)^(2-1)*
        ((isothermalOldDensity ell t)^2*Real.sin (ell*t))*Real.sin (ell*t)+
        (isothermalOldDensity ell t)^2*(Real.cos (ell*t)*ell)=
      (isothermalOldDensity ell t)^3*(1+(Real.sin (ell*t))^2):=by
    unfold isothermalOldDensity
    simp only [Nat.reduceSub,pow_one]
    field_simp
    have hh:2*Real.sin (ell*t)^2+Real.cos (ell*t)^2=1+Real.sin (ell*t)^2:=by
      nlinarith [Real.sin_sq_add_cos_sq (ell*t)]
    rw [hh]
  change HasDerivAt (fun u:ℝ=>(isothermalOldDensity ell u)^2*Real.sin (ell*u))
    (2*(isothermalOldDensity ell t)^(2-1)*
      ((isothermalOldDensity ell t)^2*Real.sin (ell*t))*Real.sin (ell*t)+
      (isothermalOldDensity ell t)^2*(Real.cos (ell*t)*ell)) t at hd
  rw [hv] at hd
  exact hd

lemma isothermal_inflated_positive (b ell t:ℝ) (hb:0<b):
    0 < isothermalInflatedDensity b ell t:=
  mul_pos hb (profile_positive _)

lemma isothermal_inflated_hasDerivAt (b ell t:ℝ) (hb:b≠0)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    HasDerivAt (isothermalInflatedDensity b ell)
      (deriv profile (isothermalOldDensity ell t/b)*
        ((isothermalOldDensity ell t)^2*Real.sin (ell*t))) t:=by
  have hH:HasDerivAt profile (deriv profile (isothermalOldDensity ell t/b))
      (isothermalOldDensity ell t/b):=
    (profile_smooth.differentiable (by simp) _).hasDerivAt
  have hd:=(hH.comp t ((isothermal_old_hasDerivAt ell t ht).div_const b)).const_mul b
  have hv:b*(deriv profile (isothermalOldDensity ell t/b)*
      (((isothermalOldDensity ell t)^2*Real.sin (ell*t))/b))=
      deriv profile (isothermalOldDensity ell t/b)*
        ((isothermalOldDensity ell t)^2*Real.sin (ell*t)):=by field_simp
  rw [hv] at hd
  unfold isothermalInflatedDensity inflatedDensity
  exact hd

def isothermalLogJet (b ell t:ℝ):ℝ:=
  deriv profile (isothermalOldDensity ell t/b)*
    ((isothermalOldDensity ell t)^2*Real.sin (ell*t))/isothermalInflatedDensity b ell t

lemma isothermal_log_hasDerivAt (b ell t:ℝ) (hb:0<b)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    HasDerivAt (fun u:ℝ=>Real.log (isothermalInflatedDensity b ell u))
      (isothermalLogJet b ell t) t:=
  (isothermal_inflated_hasDerivAt b ell t hb.ne' ht).log
    (isothermal_inflated_positive b ell t hb).ne'

lemma isothermal_log_jet_hasDerivAt (b ell t:ℝ) (hb:0<b)
    (ht:-(Real.pi/2)<ell*t ∧ ell*t<Real.pi/2):
    HasDerivAt (isothermalLogJet b ell)
      (- (isothermalInflatedDensity b ell t)^2 *
        profileCurvature (isothermalOldDensity ell t/b) (Real.sin (ell*t))) t:=by
  let f:=isothermalOldDensity ell t
  let v:=f^2*Real.sin (ell*t)
  let w:=f^3*(1+(Real.sin (ell*t))^2)
  let A:=deriv profile (f/b)
  let B:=profile (f/b)
  have hA:HasDerivAt (fun u:ℝ=>deriv profile (isothermalOldDensity ell u/b))
      (deriv (deriv profile) (f/b)*(v/b)) t:=
    ((profile_deriv_smooth.differentiable (by simp) _).hasDerivAt).comp t
      ((isothermal_old_hasDerivAt ell t ht).div_const b)
  have hnum:=hA.mul (isothermal_old_second_jet ell t ht)
  have hden:=isothermal_inflated_hasDerivAt b ell t hb.ne' ht
  have hd:=hnum.div hden (isothermal_inflated_positive b ell t hb).ne'
  have hv: ((deriv (deriv profile) (f/b)*(v/b)*v+A*w)*isothermalInflatedDensity b ell t-
        (A*v)*(A*v))/(isothermalInflatedDensity b ell t)^2=
      -(isothermalInflatedDensity b ell t)^2*profileCurvature (f/b) (Real.sin (ell*t)):=by
    have hB:B≠0:=(profile_positive (f/b)).ne'
    change _= -(isothermalInflatedDensity b ell t)^2*_
    dsimp only [isothermalInflatedDensity,inflatedDensity,profileCurvature,f,v,w,A,B] at *
    field_simp
    ring
  change HasDerivAt (isothermalLogJet b ell)
    (((deriv (deriv profile) (f/b)*(v/b)*v+A*w)*isothermalInflatedDensity b ell t-
      (A*v)*(A*v))/(isothermalInflatedDensity b ell t)^2) t at hd
  rw [hv] at hd
  exact hd

/-- Computing the genuine Euclidean Laplacian from transverse jets.
This is a local two-direction calculation, not an assumed curvature field. -/
private lemma laplacian_re_jet {g g1:ℝ→ℝ} {g2:ℝ} {z:ℂ}
    (hfirst:∀ᶠw:ℂ in nhds z,HasDerivAt g (g1 w.re) w.re)
    (hsecond:HasDerivAt g1 g2 z.re):
    Laplacian.laplacian (fun w:ℂ=>g w.re) z=g2:=by
  have heq:fderiv ℝ (fun w:ℂ=>g w.re)=ᶠ[nhds z]
      (fun w:ℂ=>g1 w.re • Complex.reCLM):=by
    filter_upwards [hfirst] with w hw
    exact (hw.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).fderiv
  have hd:=((hsecond.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).smul_const Complex.reCLM)
  have hfd:fderiv ℝ (fderiv ℝ (fun w:ℂ=>g w.re)) z=
      (g2 • Complex.reCLM).smulRight Complex.reCLM:=by
    rw [heq.fderiv_eq]
    exact hd.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,hfd,
    ContinuousLinearMap.smulRight_apply,smul_apply,
    Complex.reCLM_apply,Complex.one_re,Complex.I_re,smul_eq_mul,mul_one,mul_zero,
    zero_smul,zero_apply,add_zero]

/-- Actual curvature of the SAME inflated physical tensor in the
positive analytic coordinate z=t+i theta. -/
def physicalCollarCurvature (b ell:ℝ) (z:ℂ):ℝ:=
  -(isothermalInflatedDensity b ell z.re)^(-2:ℤ)*
    Laplacian.laplacian (fun w:ℂ=>Real.log (isothermalInflatedDensity b ell w.re)) z

theorem actual_inflated_collar_curvature (b ell:ℝ) (hb:0<b) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    physicalCollarCurvature b ell z=
      profileCurvature (isothermalOldDensity ell z.re/b) (Real.sin (ell*z.re)):=by
  have hstrip:∀ᶠw:ℂ in nhds z,-(Real.pi/2)<ell*w.re ∧ ell*w.re<Real.pi/2:=
    ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      (isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const)).mem_nhds hz
  have hfirst:∀ᶠw:ℂ in nhds z,HasDerivAt
      (fun u:ℝ=>Real.log (isothermalInflatedDensity b ell u))
      (isothermalLogJet b ell w.re) w.re:=by
    filter_upwards [hstrip] with w hw
    exact isothermal_log_hasDerivAt b ell w.re hb hw
  have hL:=laplacian_re_jet hfirst (isothermal_log_jet_hasDerivAt b ell z.re hb hz)
  rw [physicalCollarCurvature,hL]
  have hF: isothermalInflatedDensity b ell z.re≠0:=
    (isothermal_inflated_positive b ell z.re hb).ne'
  simp only [zpow_neg,pow_succ,zpow_ofNat]
  field_simp

lemma isothermal_inflated_smoothAt (b ell:ℝ) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    ContDiffAt ℝ (⊤:ℕ∞) (fun w:ℂ=>isothermalInflatedDensity b ell w.re) z:=by
  have hcos:ContDiffAt ℝ (⊤:ℕ∞) (fun w:ℂ=>Real.cos (ell*w.re)) z:=
    Real.contDiff_cos.contDiffAt.comp z (contDiffAt_const.mul Complex.reCLM.contDiff.contDiffAt)
  have hf:ContDiffAt ℝ (⊤:ℕ∞) (fun w:ℂ=>ell/Real.cos (ell*w.re)) z:=
    contDiffAt_const.div hcos (Real.cos_pos_of_mem_Ioo hz).ne'
  exact contDiffAt_const.mul (profile_smooth.contDiffAt.comp z (hf.div_const b))

/-- Exact normalization used by the common conformal geometry: the
actual weight is w=F^2, so curvature is -Delta(log w)/(2w). -/
theorem actual_collar_curvature_normal_weight (b ell:ℝ) (hb:0<b) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2):
    physicalCollarCurvature b ell z=
      -Laplacian.laplacian (fun w:ℂ=>(Real.log ((isothermalInflatedDensity b ell w.re)^2))) z/
        (2*(isothermalInflatedDensity b ell z.re)^2):=by
  have he:=curvature_weight_identity
    (fun w:ℂ=>isothermalInflatedDensity b ell w.re) z
    ((isothermal_inflated_smoothAt b ell z hz).of_le (by simp))
    (isothermal_inflated_positive b ell z.re hb)
  rw [←he]
  simp only [physicalCollarCurvature,zpow_neg,zpow_ofNat,neg_mul]
  ring

/-- The curvature formula at every point of the ORIGINAL period-one
Fermi cylinder, with the actual hyperbolic tau=tanh(r). -/
theorem actual_fermi_collar_curvature (b ell r theta:ℝ) (hb:0<b) (hell:0<ell):
    physicalCollarCurvature b ell
      ⟨isothermalHeight ell r,theta⟩=
      profileCurvature (oldFermiDensity ell r/b) (Real.sinh r/Real.cosh r):=by
  rw [actual_inflated_collar_curvature b ell hb _ (isothermal_height_range ell r hell.ne')]
  rw [isothermal_old_density_height ell r hell.ne',sin_isothermal_height ell r hell.ne']

lemma actual_collar_flat (b ell:ℝ) (hb:0<b) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2)
    (hflat:isothermalOldDensity ell z.re≤b):physicalCollarCurvature b ell z=0:=by
  rw [actual_inflated_collar_curvature b ell hb z hz]
  exact profileCurvature_flat ((div_le_one hb).mpr hflat) _

lemma actual_collar_eq_old_curvature (b ell:ℝ) (hb:0<b) (z:ℂ)
    (hz:-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2)
    (hold:3*b ≤ isothermalOldDensity ell z.re):physicalCollarCurvature b ell z= -1:=by
  rw [actual_inflated_collar_curvature b ell hb z hz]
  exact profileCurvature_old ((le_div_iff₀ hb).mpr hold) _

/-- ONE curvature bound for all actual waists ell>0 and all points in
their complete physical isothermal cylinders. In particular it is genus,
cusp, collar-width and waist independent. -/
theorem actual_collar_curvature_uniform:
    ∃K:ℝ,0<K ∧ ∀b ell:ℝ,0<b→0<ell→∀z:ℂ,
      (-(Real.pi/2)<ell*z.re ∧ ell*z.re<Real.pi/2)→
      |physicalCollarCurvature b ell z|≤K:=by
  obtain ⟨K,hK,hbound⟩:=profileCurvature_uniform
  refine ⟨K,hK,?_⟩
  intro b ell hb hell z hz
  rw [actual_inflated_collar_curvature b ell hb z hz]
  exact hbound _ _ (div_pos (isothermal_old_density_pos ell z.re hell hz) hb)
    ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩

end WP.V5.Spectral.CollarGeometry
