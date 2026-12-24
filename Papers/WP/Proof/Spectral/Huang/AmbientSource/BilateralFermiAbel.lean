import Papers.WP.Proof.Spectral.Huang.AmbientSource.ForwardAbelInversion
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The scalar bilateral integral of the actual Fermi displacement in
Huang (5.33), with both half-collars and the original Abel normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral.DetectorProof
open Set Filter MeasureTheory

/-- The radial profile at the true distance of a translation of length v
and signed Fermi radius r. The group displacement is identified separately. -/
def fermiAbelProfile (f : ℝ → ℝ) (v r : ℝ) : ℝ :=
  radialKernel f (Real.arcosh (Real.cosh v +
    2*(Real.sinh (v/2))^2*(Real.sinh r)^2))

private theorem absolute_integral_even (q : ℝ → ℝ) (hq : Function.Even q)
    (hi : IntegrableOn q (Ioi (0:ℝ))) :
    Integrable q ∧ (∫ x, q x) = 2*(∫ x in Ioi (0:ℝ), q x) := by
  let neg := fun x : ℝ => -x
  have hImage : neg '' Ioi (0:ℝ) = Iio (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact show -y < (0:ℝ) from neg_neg_of_pos (show 0 < y from hy)
    · intro hx
      exact ⟨-x,show 0 < -x from neg_pos.mpr (show x < 0 from hx),neg_neg x⟩
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt neg (-1) (Ioi (0:ℝ)) x :=
    fun x _ => (hasDerivAt_neg x).hasDerivWithinAt
  have hiN : InjOn neg (Ioi (0:ℝ)) := neg_injective.injOn
  have hLow := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hiN q
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hiN q
  have hFun : (fun x : ℝ => |(-1:ℝ)| • q (neg x)) = q := by
    funext x
    simp only [neg,abs_neg,abs_one,one_smul,hq x]
  rw [hImage,hFun] at hLow hEq
  have hi' : IntegrableOn q (Iic (0:ℝ)) := by
    rw [IntegrableOn,← restrict_Iio_eq_restrict_Iic]
    exact hLow.mpr hi
  have hAll : Integrable q := by
    have hall := hi'.union hi
    rwa [Iic_union_Ioi,integrableOn_univ] at hall
  refine ⟨hAll,?_⟩
  rw [← integral_add_compl measurableSet_Ioi hAll,compl_Ioi,
    integral_Iic_eq_integral_Iio,hEq,two_mul]

private theorem abel_half_line_change (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (v scale : ℝ) (hv : 0 ≤ v) (hScale : 0 < scale) :
    let q := fun x : ℝ => radialKernel f (Real.arcosh (Real.cosh v+(scale*x)^2))
    IntegrableOn q (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), q x) = (1/(2*scale)) *
        (∫ ρ in Ioi v, radialKernel f ρ*Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh v)) ∧
      (∫ x in Ioi (0:ℝ), ‖q x‖) = (1/(2*scale)) *
        (∫ ρ in Ioi v, ‖radialKernel f ρ*Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh v)‖) := by
  dsimp only
  let q := fun x : ℝ => radialKernel f (Real.arcosh (Real.cosh v+(scale*x)^2))
  let g := fun ρ : ℝ => Real.sqrt (Real.cosh ρ-Real.cosh v)/scale
  let h := fun ρ : ℝ => Real.sinh ρ/(2*Real.sqrt (Real.cosh ρ-Real.cosh v))/scale
  have hC (ρ : ℝ) (hρ : v < ρ) : Real.cosh v < Real.cosh ρ :=
    Real.cosh_strictMonoOn hv (hv.trans hρ.le) hρ
  have hgImage : g '' Ioi v = Ioi (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨ρ,hρ,rfl⟩
      exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (hC ρ hρ))) hScale
    · intro hx
      let b := Real.cosh v+(scale*x)^2
      have hb : Real.cosh v < b := lt_add_of_pos_right _ (sq_pos_of_pos (mul_pos hScale hx))
      have hb1 : 1 ≤ b := (Real.one_le_cosh _).trans hb.le
      let ρ := Real.arcosh b
      refine ⟨ρ,?_,?_⟩
      · apply (Real.cosh_strictMonoOn.lt_iff_lt hv (Real.arcosh_nonneg hb1)).mp
        rw [show Real.cosh ρ = b from Real.cosh_arcosh hb1]
        exact hb
      · change Real.sqrt (Real.cosh ρ-Real.cosh v)/scale = x
        rw [show Real.cosh ρ = b from Real.cosh_arcosh hb1]
        dsimp [b]
        rw [add_sub_cancel_left,Real.sqrt_sq (mul_nonneg hScale.le (le_of_lt hx)),mul_comm,
          mul_div_cancel_right₀ _ hScale.ne']
  have hgInj : InjOn g (Ioi v) := by
    intro ρ hρ σ hσ he
    have hx := (div_left_inj' hScale.ne').mp he
    have h' := congrArg (fun x : ℝ => x^2) hx
    change Real.sqrt (Real.cosh ρ-Real.cosh v)^2 = Real.sqrt (Real.cosh σ-Real.cosh v)^2 at h'
    rw [Real.sq_sqrt (sub_nonneg.mpr (hC ρ hρ).le), Real.sq_sqrt (sub_nonneg.mpr (hC σ hσ).le)] at h'
    exact Real.cosh_strictMonoOn.injOn (hv.trans hρ.le) (hv.trans hσ.le) (by linarith only [h'])
  have hgDeriv : ∀ ρ ∈ Ioi v, HasDerivWithinAt g (h ρ) (Ioi v) ρ := by
    intro ρ hρ
    exact ((((Real.hasDerivAt_cosh ρ).sub_const (Real.cosh v)).sqrt
      (sub_ne_zero.mpr (hC ρ hρ).ne')).div_const scale).hasDerivWithinAt
  have hG (ρ : ℝ) (hρ : v < ρ) : q (g ρ) = radialKernel f ρ := by
    change radialKernel f (Real.arcosh (Real.cosh v +
      (scale*(Real.sqrt (Real.cosh ρ-Real.cosh v)/scale))^2)) = radialKernel f ρ
    rw [mul_div_cancel₀ _ hScale.ne', Real.sq_sqrt (sub_nonneg.mpr (hC ρ hρ).le),add_sub_cancel,
      Real.arcosh_cosh (hv.trans hρ.le)]
  let w := fun ρ => radialKernel f ρ*Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh v)
  have hPoint (ρ : ℝ) (hρ : ρ ∈ Ioi v) : |h ρ| • q (g ρ) = (1/(2*scale))*w ρ := by
    have hn : 0 ≤ h ρ := by
      dsimp only [h]
      exact div_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (hv.trans hρ.le)) (by positivity)) hScale.le
    rw [abs_of_nonneg hn,smul_eq_mul,hG ρ hρ]
    dsimp only [h,w]
    ring
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hgDeriv hgInj q
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hgDeriv hgInj q
  rw [hgImage] at hInt hEq
  have hwi : IntegrableOn w (Ioi v) := integrable_forward_abel_radialKernel f hSmooth hSupport v hv
  have hAE : (fun ρ => |h ρ| • q (g ρ)) =ᵐ[volume.restrict (Ioi v)] fun ρ => (1/(2*scale))*w ρ :=
    (ae_restrict_mem measurableSet_Ioi).mono hPoint
  refine ⟨hInt.mpr ((hwi.const_mul _).congr hAE.symm),?_,?_⟩
  · rw [hEq,integral_congr_ae hAE,integral_const_mul]
  · have hn := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hgDeriv hgInj
      (fun x => ‖q x‖)
    rw [hgImage] at hn
    have hNorm : (fun ρ => |h ρ| • ‖q (g ρ)‖) =ᵐ[volume.restrict (Ioi v)]
        fun ρ => (1/(2*scale))*‖w ρ‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have hN := congrArg (‖·‖) (hPoint ρ hρ)
      rw [norm_smul,Real.norm_eq_abs (|h ρ|),abs_abs,norm_mul,
        Real.norm_eq_abs (1/(2*scale)),abs_of_nonneg (by positivity : 0 ≤ 1/(2*scale))] at hN
      exact hN
    rw [hn,integral_congr_ae hNorm,integral_const_mul]

/-- The bilateral signed Fermi integral equals the printed radial factor
of one oriented hyperbolic repetition. -/
theorem bilateral_fermi_abel (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (v : ℝ) (hv : 0 < v) :
    Integrable (fun r => fermiAbelProfile f v r*Real.cosh r) ∧
      (∫ r, fermiAbelProfile f v r*Real.cosh r) = f v/(2*Real.sinh (v/2)) := by
  let scale := Real.sqrt 2*Real.sinh (v/2)
  have hs : 0 < Real.sinh (v/2) := Real.sinh_pos_iff.mpr (half_pos hv)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  let q := fun x : ℝ => radialKernel f (Real.arcosh (Real.cosh v+(scale*x)^2))
  have hHalf := abel_half_line_change f hSmooth hSupport v scale hv.le hScale
  have hEven : Function.Even q := by
    intro x
    dsimp only [q]
    rw [mul_neg,neg_sq]
  have hQ := absolute_integral_even q hEven hHalf.1
  have hImage : Real.sinh '' (univ : Set ℝ) = univ := by
    ext x
    exact ⟨fun _ => mem_univ _,fun _ => ⟨Real.arsinh x,mem_univ _,Real.sinh_arsinh x⟩⟩
  have hDeriv : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt Real.sinh (Real.cosh r) univ r :=
    fun r _ => (Real.hasDerivAt_sinh r).hasDerivWithinAt
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hDeriv
    Real.sinh_strictMono.injective.injOn q
  have hEq := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hDeriv
    Real.sinh_strictMono.injective.injOn q
  have hPoint : (fun r => |Real.cosh r| • q (Real.sinh r)) = fun r => fermiAbelProfile f v r*Real.cosh r := by
    funext r
    rw [abs_of_pos (Real.cosh_pos r),smul_eq_mul,mul_comm]
    unfold q fermiAbelProfile
    have hScalesq : scale^2 = 2 * (Real.sinh (v/2))^2 := by
      dsimp [scale]
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    rw [mul_pow,hScalesq]
  rw [hImage,hPoint,integrableOn_univ,integrableOn_univ] at hI
  rw [hImage,hPoint,Measure.restrict_univ] at hEq
  refine ⟨hI.mp hQ.1,?_⟩
  rw [← hEq,hQ.2,hHalf.2.1]
  let w := ∫ ρ in Ioi v, radialKernel f ρ*Real.sinh ρ / Real.sqrt (Real.cosh ρ-Real.cosh v)
  have hW : Real.sqrt 2*w = f v := forward_abel_of_radialKernel f hSmooth hSupport v hv.le
  change 2*(1/(2*scale)*w) = f v/(2*Real.sinh (v/2))
  rw [← hW]
  dsimp [scale]
  field_simp [hs.ne', ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))]
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- The horizontal integral of the actual Abel kernel in the original
Iwasawa coordinates at height `exp u`. -/
theorem horocyclic_abel_integral (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (hEven : Function.Even f) (u : ℝ) :
    let q := fun v : ℝ => radialKernel f (Real.arcosh (Real.cosh u+v^2/2))
    Integrable q ∧ (∫ v : ℝ, q v) = f u ∧
      (∫ v : ℝ, ‖q v‖) ≤ ∫ t : ℝ, ‖deriv f t‖ := by
  dsimp only
  let scale : ℝ := (Real.sqrt 2)⁻¹
  have hSqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hScale : 0 < scale := inv_pos.mpr hSqrt
  let g := fun v : ℝ => radialKernel f (Real.arcosh (Real.cosh |u|+(scale*v)^2))
  have hg : g = fun v : ℝ => radialKernel f (Real.arcosh (Real.cosh u+v^2/2)) := by
    funext v
    dsimp only [g,scale]
    rw [Real.cosh_abs,mul_pow,inv_pow,Real.sq_sqrt (by norm_num)]
    congr 3
    ring
  have hHalf := abel_half_line_change f hSmooth hSupport |u| scale (abs_nonneg _) hScale
  have hgEven : Function.Even g := by
    intro v
    dsimp only [g]
    rw [mul_neg,neg_sq]
  have hG := absolute_integral_even g hgEven hHalf.1
  rw [← hg]
  have hC : 2*(1/(2*scale)) = Real.sqrt 2 := by
    dsimp [scale]
    field_simp [hSqrt.ne']
  refine ⟨hG.1,?_,?_⟩
  · rw [hG.2,hHalf.2.1,← mul_assoc,hC,Real.cosh_abs]
    exact forward_abel_of_even_radialKernel f hSmooth hSupport hEven u
  · have hGN := absolute_integral_even (fun v => ‖g v‖)
      (fun v => congrArg (‖·‖) (hgEven v)) hHalf.1.norm
    have hBound : (∫ v : ℝ, ‖g v‖) ≤ ∫ t : ℝ, ‖deriv f t‖ := by
      rw [hGN.2,hHalf.2.2,← mul_assoc,hC]
      have hA := forward_abel_radial_norm_bound f hSmooth hSupport |u| (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left hA hSqrt.le).trans_eq (by
        rw [← mul_assoc,mul_inv_cancel₀ hSqrt.ne',one_mul])
    simpa only [hg] using hBound

end WP.V5.AmbientSpectral
