import Papers.WP.Proof.Spectral.PattersonSullivan.CenteredKernelDerivatives
import Papers.WP.Proof.Geometry.CuspOpeningOldLipschitz
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalGradientLipschitz
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy

/-! A radial trial on the same original quotient, with the sharp constant
in its physical weak gradient estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel
open WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Stage1.FermiCollar ClassicalTargets

def radialTrialProfile (a r : ℝ) : ℝ := (Real.cosh r)^(-a)

theorem radialTrialProfile_pos (a r : ℝ) : 0 < radialTrialProfile a r :=
  Real.rpow_pos_of_pos (Real.cosh_pos r) _

theorem radialTrialProfile_le_one {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    radialTrialProfile a r ≤ 1 := by
  unfold radialTrialProfile
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (Real.one_le_cosh r) (neg_nonpos.mpr ha)

theorem radialTrialProfile_antitoneOn {a : ℝ} (ha : 0 ≤ a) :
    AntitoneOn (radialTrialProfile a) (Ici 0) := by
  intro r hr t ht hrt
  exact Real.rpow_le_rpow_of_nonpos (Real.cosh_pos r)
    (Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hr,abs_of_nonneg ht]))
    (neg_nonpos.mpr ha)

private theorem radialTrialProfile_hasDerivAt (a r : ℝ) :
    HasDerivAt (radialTrialProfile a)
      ((-a*(Real.cosh r)^(-a-1))*Real.sinh r) r :=
  (hasDerivAt_poincare_rpow a (Real.cosh_pos r)).comp r (Real.hasDerivAt_cosh r)

theorem radialTrialProfile_lipschitz {a : ℝ} (ha : 0 ≤ a) :
    LipschitzWith ⟨a,ha⟩ (radialTrialProfile a) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun r => (radialTrialProfile_hasDerivAt a r).differentiableAt)
  intro r
  have hc := Real.cosh_pos r
  have hS : |Real.sinh r| ≤ Real.cosh r := by
    apply (sq_le_sq₀ (abs_nonneg _) hc.le).mp
    rw [sq_abs]
    linarith only [Real.cosh_sq_sub_sinh_sq r]
  change ‖deriv (radialTrialProfile a) r‖ ≤ a
  rw [(radialTrialProfile_hasDerivAt a r).deriv,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_neg,abs_of_nonneg ha,abs_of_nonneg (Real.rpow_nonneg hc.le _)]
  calc
    _ ≤ (a*(Real.cosh r)^(-a-1))*Real.cosh r :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg ha (Real.rpow_nonneg hc.le _))
    _ = a*radialTrialProfile a r := by
      rw [radialTrialProfile, mul_assoc, Real.rpow_sub hc, Real.rpow_one, div_mul_cancel₀ _ hc.ne']
    _ ≤ a*1 := mul_le_mul_of_nonneg_left (radialTrialProfile_le_one ha r) ha
    _ = _ := mul_one _

def quotientRadialTrial (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] (a : ℝ) (o : ℍ)
    (q : OrbitSurface G) : ℝ :=
  radialTrialProfile a (dist q (OrbitSurface.projection G o))

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G]

theorem quotientRadialTrial_lipschitz {a : ℝ} (ha : 0 ≤ a) (o : ℍ) :
    LipschitzWith ⟨a,ha⟩ (quotientRadialTrial G a o) := by
  have hDist : LipschitzWith 1 (fun q : OrbitSurface G => dist q (OrbitSurface.projection G o)) :=
    LipschitzWith.of_dist_le_mul (fun q t => by
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using
        abs_dist_sub_le q t (OrbitSurface.projection G o))
  let c : NNReal := ⟨a,ha⟩
  have h : LipschitzWith (c*1) (quotientRadialTrial G a o) :=
    (radialTrialProfile_lipschitz ha).comp hDist
  rw [mul_one] at h
  exact h

theorem quotientRadialTrial_pos (a : ℝ) (o : ℍ) (q : OrbitSurface G) :
    0 < quotientRadialTrial G a o q := radialTrialProfile_pos _ _

private theorem centeredGradient_sq_le (a : ℝ) (p : ℍ) {z : ℂ} (hz : 0 < z.im) :
    z.im^2*((centeredGradient p a z 1)^2+(centeredGradient p a z Complex.I)^2)
      ≤ a^2*(centeredKernel p a z)^2 := by
  let w := centerNormalize p z
  have hw : 0 < w.im := centerNormalize_mem p hz
  let T := coshRadius w
  have hT : 0 < T := coshRadius_pos hw
  have hGrad : w.im^2*((radialX w)^2+(radialY w)^2)=T^2-1 := radialGradient_squared hw.ne'
  have hScale : z.im^2*(p.im⁻¹)^2 = w.im^2 := by
    rw [show w.im = z.im/p.im from centerNormalize_im p z,div_eq_mul_inv,mul_pow]
  have hKernel : centeredKernel p a z = T^(-a) := rfl
  have hPow : T^(-a-1)*T=T^(-a) := by
    rw [Real.rpow_sub hT,Real.rpow_one,div_mul_cancel₀ _ hT.ne']
  have h1 : centeredGradient p a z 1 = p.im⁻¹ * (kernelFirstCoefficient a w * radialX w) := by
    simp [centeredGradient,kernelGradient,radialGradient,w]
  have hI : centeredGradient p a z Complex.I = p.im⁻¹ * (kernelFirstCoefficient a w * radialY w) := by
    simp [centeredGradient,kernelGradient,radialGradient,w]
  rw [h1,hI,hKernel]
  calc
    _ = (kernelFirstCoefficient a w)^2 *
        ((z.im^2*(p.im⁻¹)^2)*((radialX w)^2+(radialY w)^2)) := by ring
    _ = (kernelFirstCoefficient a w)^2*(T^2-1) := by rw [hScale,hGrad]
    _ ≤ (kernelFirstCoefficient a w)^2*T^2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (sq_nonneg _)
    _ = (kernelFirstCoefficient a w*T)^2 := (mul_pow ..).symm
    _ = _ := by
      change ((-a*T^(-a-1))*T)^2 = _
      rw [mul_assoc,hPow,mul_pow,neg_sq]

private theorem quotientRadialTrial_centered_le {a : ℝ} (ha : 0 ≤ a) (o w : ℍ) (g : G) :
    centeredKernel (g • o) a w ≤ quotientRadialTrial G a o (OrbitSurface.projection G w) := by
  rw [centeredKernel_eq,dist_comm (g • o) w]
  apply radialTrialProfile_antitoneOn ha dist_nonneg dist_nonneg
  simpa only [OrbitSurface.projection_smul] using OrbitSurface.dist_projection_le G w (g • o)

theorem quotientRadialTrial_gradient_le {a : ℝ} (ha : 0 ≤ a) (o z : ℍ)
    (hd : DifferentiableAt ℝ (originalRealLift G (quotientRadialTrial G a o)) (z.re,z.im)) :
    originalGradientNormSq G (quotientRadialTrial G a o) z ≤
      a^2 * (quotientRadialTrial G a o (OrbitSurface.projection G z))^2 := by
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq G z o
  let L := originalRealLift G (quotientRadialTrial G a o)
  let e := Complex.equivRealProdCLM.symm
  let K := centeredKernel (g • o) a ∘ e
  have he : e (z.re,z.im) = (z : ℂ) := Complex.ext rfl rfl
  have hLift (p : ℍ) : L (p.re,p.im) = quotientRadialTrial G a o (OrbitSurface.projection G p) :=
    old_opening_plane_lift_projection G (quotientRadialTrial G a o) p
  have h0 : K (z.re,z.im) = L (z.re,z.im) := by
    rw [show K (z.re,z.im) = centeredKernel (g • o) a z by simp [K,he],
      centeredKernel_eq,dist_comm (g • o) z,← hg,hLift]
    rfl
  have hMin : IsLocalMin (L-K) (z.re,z.im) := by
    have hN : ∀ᶠ w : Plane in 𝓝 (z.re,z.im), 0 < w.2 :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos
    filter_upwards [hN] with w hw
    let p : ℍ := ⟨e w,hw⟩
    change L (z.re,z.im)-K (z.re,z.im) ≤ L (p.re,p.im)-K w
    rw [h0,sub_self,hLift,sub_nonneg]
    exact quotientRadialTrial_centered_le G ha o p g
  have hD : HasFDerivAt K ((centeredGradient (g • o) a z).comp e.toContinuousLinearMap) (z.re,z.im) := by
    have h := (centeredKernel_hasFDerivAt (g • o) a (z := (z : ℂ)) z.im_pos)
    rw [← he] at h
    exact h.comp (z.re,z.im) e.hasFDerivAt
  have hEq : fderiv ℝ L (z.re,z.im) =
      (centeredGradient (g • o) a z).comp e.toContinuousLinearMap := by
    have h := hMin.fderiv_eq_zero
    rw [(hd.hasFDerivAt.sub hD).fderiv,sub_eq_zero] at h
    exact h
  have hx : e (1,0) = 1 := Complex.ext rfl rfl
  have hy : e (0,1) = Complex.I := Complex.ext rfl rfl
  unfold originalGradientNormSq
  change z.im^2*((fderiv ℝ L (z.re,z.im) (1,0))^2+
      (fderiv ℝ L (z.re,z.im) (0,1))^2) ≤ _
  rw [hEq]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hx,hy]
  have hc := centeredGradient_sq_le a (g • o) (z := (z : ℂ)) z.im_pos
  have hVal : centeredKernel (g • o) a z = quotientRadialTrial G a o (OrbitSurface.projection G z) := by
    rw [← hLift,← h0]
    simp [K,he]
  rwa [hVal] at hc

#print axioms quotientRadialTrial_lipschitz
#print axioms quotientRadialTrial_gradient_le

end WP.V5.Spectral.PattersonSullivan
