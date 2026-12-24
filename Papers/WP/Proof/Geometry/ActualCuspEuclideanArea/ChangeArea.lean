import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.Derivative
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspEuclideanArea
open Set MeasureTheory
open scoped _root_.Topology ENNReal

/-- The genuine positive exponential at the original physical real
coordinates. Its source measure is ordinary dtheta*du. -/
def expPhysical (p:ℝ×ℝ):ℂ:=expDisk (Complex.measurableEquivRealProd.symm p)

lemma expPhysical_eq (theta u:ℝ):
    expPhysical (theta,u)=
      (Real.exp (-2*Real.pi*u):ℂ)*Complex.exp ((2*Real.pi*theta:ℝ)*Complex.I):=by
  unfold expPhysical expDisk Function.Periodic.qParam
  simp only [Complex.measurableEquivRealProd_symm_apply,Complex.ofReal_one,div_one]
  have hcoord:({re:=theta,im:=u}:ℂ)=(theta:ℂ)+(u:ℂ)*Complex.I:=by
    apply Complex.ext <;> simp
  rw [hcoord]
  have hh:2*(Real.pi:ℂ)*Complex.I*((theta:ℂ)+(u:ℂ)*Complex.I)=
      ((-2*Real.pi*u:ℝ):ℂ)+((2*Real.pi*theta:ℝ):ℂ)*Complex.I:=by
    apply Complex.ext <;> simp
  rw [hh,Complex.exp_add,←Complex.ofReal_exp]

lemma expPhysical_norm (p:ℝ×ℝ):‖expPhysical p‖=Real.exp (-2*Real.pi*p.2):=by
  exact expDisk_norm _

/-- Every nonzero point of the open disk occurs in the SAME half-open
fundamental strip. Integer normalization changes neither the point nor
its actual height. -/
theorem expDisk_image_positive_strip:
    expDisk '' {z:ℂ|z.re∈Ico (0:ℝ) 1 ∧ 0<z.im}=
      {w:ℂ|w≠0 ∧ ‖w‖<1}:=by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.re∈Ico (0:ℝ) 1 ∧ 0<z.im at hz
    refine ⟨expDisk_ne_zero z,?_⟩
    rw [expDisk_norm,Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hz.2
  · intro hw
    have hr:w∈{w:ℂ|w≠0 ∧ ‖w‖<Real.exp (-2*Real.pi*0/1)}:=by
      simpa only [mul_zero,zero_div,Real.exp_zero] using hw
    rw [←WP.V5.Local.ConformalWitness.CuspPuncturedDisk.qParam_image_halfPlane 1
      zero_lt_one 0] at hr
    obtain ⟨z,hz,he⟩:=hr
    change 0<z.im at hz
    refine ⟨z-(⌊z.re⌋:ℂ),⟨?_,?_⟩,?_⟩
    · change 0≤z.re-(⌊z.re⌋:ℝ) ∧ z.re-(⌊z.re⌋:ℝ)<1
      rw [Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    · simpa only [Complex.sub_im,Complex.intCast_im,sub_zero] using hz
    · calc
        expDisk (z-(⌊z.re⌋:ℂ))=expDisk z:=by
          have hh:=WP.V5.Local.ConformalWitness.CuspPuncturedDisk.qParam_add_int_period
            1 one_ne_zero z (-⌊z.re⌋)
          simpa only [expDisk,Int.cast_neg,Complex.ofReal_one,mul_one,sub_eq_add_neg] using hh
        _=w:=he

/-- Exact change of area on EVERY Borel piece of the original half-open
angular strip, for arbitrary nonnegative test functions. -/
theorem expDisk_lintegral_image {s:Set ℂ} (hs:MeasurableSet s)
    (hstrip:∀z∈s,z.re∈Ico (0:ℝ) 1) (g:ℂ→ℝ≥0∞):
    ∫⁻w in expDisk '' s,g w=
      ∫⁻z in s,ENNReal.ofReal ((2*Real.pi)^2*‖expDisk z‖^2)*g (expDisk z):=by
  have hi:InjOn expDisk s:=expDisk_injOn_strip.mono hstrip
  have hh:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z _=>(expDisk_hasFDerivAt z).hasFDerivWithinAt) hi g
  rw [hh]
  apply setLIntegral_congr_fun hs
  intro z _hz
  dsimp only
  rw [expDiskDerivative_det,abs_of_nonneg (by positivity)]

/-- Physical theta/u coordinates carry the positive Jacobian
(2*pi)^2 exp(-4*pi*u), with the full circumference normalization. -/
theorem expPhysical_lintegral_image {s:Set (ℝ×ℝ)} (hs:MeasurableSet s)
    (hstrip:∀p∈s,p.1∈Ico (0:ℝ) 1) (g:ℂ→ℝ≥0∞):
    ∫⁻w in expPhysical '' s,g w=
      ∫⁻p in s,ENNReal.ofReal ((2*Real.pi)^2*‖expPhysical p‖^2)*g (expPhysical p):=by
  have hm:=Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hh:=expDisk_lintegral_image (hm.measurableSet_image.mpr hs)
    (by rintro z ⟨p,hp,rfl⟩;exact hstrip p hp) g
  rw [image_image] at hh
  change (∫⁻w in expPhysical '' s,g w)=_ at hh
  rw [hh,←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb hm]
  rfl

end WP.V5.Spectral.CuspEuclideanArea
