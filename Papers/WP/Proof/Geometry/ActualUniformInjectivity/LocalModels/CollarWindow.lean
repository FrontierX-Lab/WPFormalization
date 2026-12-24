import Papers.WP.Proof.Geometry.ActualCollarGeometry.IsothermalMetric
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Constants

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.CollarGeometry

/-- The actual cosine coefficient controls both distances to the two
ends of the original isothermal strip. No compactness in ell is used. -/
lemma cos_strip_gaps (x : ℝ) (hx : -(Real.pi/2) < x ∧ x < Real.pi/2) :
    Real.cos x ≤ x+Real.pi/2 ∧ Real.cos x ≤ Real.pi/2-x := by
  have hp : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  have hR := Real.abs_cos_sub_cos_le x (Real.pi/2)
  have hL := Real.abs_cos_sub_cos_le x (-(Real.pi/2))
  simp only [Real.cos_pi_div_two,Real.cos_neg,sub_zero,abs_of_pos hp] at hR hL
  rw [abs_of_neg (sub_neg.mpr hx.2)] at hR
  rw [abs_of_pos (sub_pos.mpr hx.1)] at hL
  constructor <;> linarith

/-- A fixed transverse window in the ORIGINAL positive isothermal
coordinate, uniform for ALL ell>0, including ell tending to zero.
The whole window stays in the genuine strip and inside its six-b buffer. -/
theorem isothermal_buffer_window (b ell t0 t : ℝ) (hb : 0 < b) (hell : 0 < ell)
    (h0 : -(Real.pi/2) < ell*t0 ∧ ell*t0 < Real.pi/2)
    (hf : isothermalOldDensity ell t0 ≤ 4*b)
    (ht : |t-t0| ≤ 1/(12*b)) :
    (-(Real.pi/2) < ell*t ∧ ell*t < Real.pi/2) ∧
      2*b ≤ isothermalInflatedDensity b ell t ∧
      isothermalInflatedDensity b ell t ≤ 6*b := by
  have hc0 : 0 < Real.cos (ell*t0) := Real.cos_pos_of_mem_Ioo h0
  have h4 : ell/(4*b) ≤ Real.cos (ell*t0) := by
    apply (div_le_iff₀ (by positivity : 0 < 4*b)).mpr
    have h := (div_le_iff₀ hc0).mp hf
    simpa only [isothermalOldDensity,mul_comm] using h
  have hd : |ell*t-ell*t0| ≤ ell/(12*b) := by
    rw [←mul_sub,abs_mul,abs_of_pos hell]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht hell.le
  have he : ell/(4*b)-ell/(12*b)=ell/(6*b) := by
    field_simp; ring
  have hpos : 0 < ell/(6*b) := by positivity
  have hstrict : ell/(12*b) < Real.cos (ell*t0) := by linarith
  have hgap := cos_strip_gaps (ell*t0) h0
  have hstrip : -(Real.pi/2) < ell*t ∧ ell*t < Real.pi/2 := by
    have hd' := abs_le.mp hd
    constructor <;> linarith
  have hcos := Real.abs_cos_sub_cos_le (ell*t) (ell*t0)
  have hcoslower : ell/(6*b) ≤ Real.cos (ell*t) := by
    have h := (abs_le.mp (hcos.trans hd)).1
    linarith
  have hfold : isothermalOldDensity ell t ≤ 6*b := by
    apply (div_le_iff₀ (Real.cos_pos_of_mem_Ioo hstrip)).mpr
    have hm := mul_le_mul_of_nonneg_left hcoslower (show 0 ≤ 6*b by positivity)
    have heq : 6*b*(ell/(6*b))=ell := by field_simp
    rw [heq] at hm
    simpa only [mul_comm] using hm
  have hF := inflated_density_bounds b (isothermalOldDensity ell t) hb
  refine ⟨hstrip,hF.1,?_⟩
  exact hF.2.2.trans (max_le (by linarith) hfold)

/-- The extra angular margin is smaller than one true physical period. -/
def collarWindowRadius (b : ℝ) : ℝ := min (1/(12*b)) (1/8)

lemma collarWindowRadius_positive (b : ℝ) (hb : 0 < b) : 0 < collarWindowRadius b :=
  lt_min (by positivity) (by norm_num)

/-- Uniform positive tensor bounds on a true Euclidean coordinate disk,
including every point of the four-b core and both sides/interfaces. -/
theorem physical_collar_window (b ell r : ℝ) (hb : 0 < b) (hell : 0 < ell)
    (hf : oldFermiDensity ell r ≤ 4*b) (theta : ℝ) (z : ℂ)
    (hz : ‖z-(⟨isothermalHeight ell r,theta⟩ : ℂ)‖ ≤ collarWindowRadius b) :
    (-(Real.pi/2) < ell*z.re ∧ ell*z.re < Real.pi/2) ∧
      (2*b)^2 ≤ (isothermalInflatedDensity b ell z.re)^2 ∧
      (isothermalInflatedDensity b ell z.re)^2 ≤ (6*b)^2 ∧
      |z.im-theta| ≤ 1/8 := by
  have ht : |z.re-isothermalHeight ell r| ≤ 1/(12*b) := by
    have h := (Complex.abs_re_le_norm (z-(⟨isothermalHeight ell r,theta⟩ : ℂ))).trans hz
    exact h.trans (min_le_left _ _)
  have htheta : |z.im-theta| ≤ 1/8 := by
    have h := (Complex.abs_im_le_norm (z-(⟨isothermalHeight ell r,theta⟩ : ℂ))).trans hz
    exact h.trans (min_le_right _ _)
  have h := isothermal_buffer_window b ell (isothermalHeight ell r) z.re hb hell
    (isothermal_height_range ell r hell.ne')
    (by rwa [isothermal_old_density_height ell r hell.ne']) ht
  refine ⟨h.1,?_,?_,htheta⟩ <;> nlinarith [h.2.1,h.2.2]
end WP.V5.Spectral.UniformInjectivity
