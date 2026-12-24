import Papers.WP.Proof.Geometry.ActualCollarInflation.Profile

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CollarInflation
open Set MeasureTheory
open scoped _root_.Topology

/-- The ORIGINAL appK modified circumference F=b*H(f/b). -/
def inflatedDensity (b f:ℝ):ℝ:=b*profile (f/b)

lemma inflated_density_bounds (b f:ℝ)(hb:0<b):
    2*b ≤ inflatedDensity b f ∧ f ≤ inflatedDensity b f ∧
      inflatedDensity b f ≤  max (5*b) f := by
  have hlo:=profile_ge_two_and_self (f/b)
  have hhi:=mul_le_mul_of_nonneg_left (profile_upper (f/b)) hb.le
  have hbf:b*(f/b)=f:=by field_simp
  refine ⟨?_,?_,?_⟩
  · simpa only [inflatedDensity,mul_comm b 2] using mul_le_mul_of_nonneg_left hlo.1 hb.le
  · simpa only [inflatedDensity,hbf] using mul_le_mul_of_nonneg_left hlo.2 hb.le
  · simpa only [inflatedDensity,mul_max_of_nonneg _ _ hb.le,hbf,mul_comm b 5] using hhi

lemma inflated_density_eq_two (b f:ℝ)(hb:0<b)(hf:f ≤ b):
    inflatedDensity b f=2*b := by
  rw [inflatedDensity,profile_eq_two _ ((div_le_one hb).mpr hf)]
  ring

lemma inflated_density_eq_old (b f:ℝ)(hb:0<b)(hf:3*b ≤ f):
    inflatedDensity b f=f := by
  rw [inflatedDensity,profile_eq_self _ ((le_div_iff₀ hb).mpr hf)]
  field_simp

/-- Literal physical period-one Fermi circumference of the SAME old collar. -/
def oldFermiDensity (ell r:ℝ):ℝ:=ell*Real.cosh r

def inflatedFermiDensity (b ell r:ℝ):ℝ:=inflatedDensity b (oldFermiDensity ell r)

def addedFermiArea (b ell r:ℝ):ℝ:=
  ((inflatedFermiDensity b ell r)^2-(oldFermiDensity ell r)^2)/oldFermiDensity ell r

lemma old_fermi_density_pos (ell r:ℝ)(hell:0<ell):0<oldFermiDensity ell r:=
  mul_pos hell (Real.cosh_pos r)

lemma inflated_fermi_smooth (b ell:ℝ):ContDiff ℝ (⊤:ℕ∞) (inflatedFermiDensity b ell) := by
  exact contDiff_const.mul (profile_smooth.comp
    ((contDiff_const.mul Real.contDiff_cosh).div_const b))

lemma added_fermi_area_nonneg (b ell r:ℝ)(hb:0<b)(hell:0<ell):0 ≤ addedFermiArea b ell r := by
  have hp:=old_fermi_density_pos ell r hell
  have hi:=inflated_density_bounds b (oldFermiDensity ell r) hb
  have hle:oldFermiDensity ell r ≤ inflatedFermiDensity b ell r:=hi.2.1
  exact div_nonneg (by nlinarith [sq_nonneg (inflatedFermiDensity b ell r-oldFermiDensity ell r)]) hp.le

lemma added_fermi_area_bound (b ell r:ℝ)(hb:0<b)(hell:0<ell):
    addedFermiArea b ell r ≤ 25*b^2/(ell*Real.cosh r) := by
  have hp:=old_fermi_density_pos ell r hell
  by_cases hf:3*b ≤ oldFermiDensity ell r
  · have he:inflatedFermiDensity b ell r=oldFermiDensity ell r:=inflated_density_eq_old b _ hb hf
    rw [addedFermiArea,he,sub_self,zero_div]
    positivity
  · have hf':oldFermiDensity ell r ≤ 5*b:=by linarith
    have hi:=inflated_density_bounds b (oldFermiDensity ell r) hb
    have hi5:inflatedFermiDensity b ell r ≤ 5*b:=by simpa only [inflatedFermiDensity,max_eq_left hf'] using hi.2.2
    change (_-_)/oldFermiDensity ell r ≤ _/oldFermiDensity ell r
    apply div_le_div_of_nonneg_right _ hp.le
    have hin:0 ≤ inflatedFermiDensity b ell r:=hp.le.trans hi.2.1
    nlinarith [sq_nonneg (oldFermiDensity ell r)]

/-- Energy cancellation for the EXPLICIT new Fermi tensor
(F/f)^2 dr^2+F^2 dtheta^2 and its area density F^2/f. -/
lemma inflated_fermi_energy_cancellation (b ell r:ℝ)(hb:0<b)(hell:0<ell)(dr dt:ℂ) :
    (((oldFermiDensity ell r/inflatedFermiDensity b ell r)^2*‖dr‖^2+
      (1/inflatedFermiDensity b ell r)^2*‖dt‖^2)*
        ((inflatedFermiDensity b ell r)^2/oldFermiDensity ell r))=
      oldFermiDensity ell r*‖dr‖^2+‖dt‖^2/oldFermiDensity ell r := by
  have hf:oldFermiDensity ell r≠0:=(old_fermi_density_pos ell r hell).ne'
  have hF:inflatedFermiDensity b ell r≠0:=by
    have hi:2*b ≤ inflatedFermiDensity b ell r:=(inflated_density_bounds b _ hb).1
    exact ne_of_gt (lt_of_lt_of_le (by positivity) hi)
  field_simp

end WP.V5.Spectral.CollarInflation
