import Papers.WP.Proof.Geometry.ActualFilledWeightArea.OldModified
import Papers.WP.Proof.Geometry.ActualFilledCapWeight.ActualCenter

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open Set MeasureTheory
open scoped _root_.Topology ENNReal

/-- Original stock coordinate, with its actual unit phase. -/
def stockQ (c z : ℂ) : ℂ := (capRadius:ℂ)*expDisk z*c

lemma stockQ_hasDerivAt (c z : ℂ) :
    HasDerivAt (stockQ c) ((2*(Real.pi:ℂ)*Complex.I)*stockQ c z) z := by
  unfold stockQ
  convert ((expDisk_hasDerivAt z).const_mul (capRadius:ℂ)).mul_const c using 1
  ring

lemma stockQ_lintegral_image (c : ℂ) (hc : ‖c‖=1) {s : Set (ℝ×ℝ)}
    (hs : MeasurableSet s) (hstrip : ∀p∈s,p.1∈Ico (0:ℝ) 1) (g : ℂ→ℝ≥0∞) :
    (∫⁻w in (fun p => stockQ c (Complex.measurableEquivRealProd.symm p)) '' s,
      ENNReal.ofReal (centerWeight w)*g w) =
    ∫⁻p in s, ENNReal.ofReal ((CuspDisk.density capCircumference p.2)^2)*
      g (stockQ c (Complex.measurableEquivRealProd.symm p)) := by
  let t := Complex.measurableEquivRealProd.symm '' s
  have ht : MeasurableSet t := Complex.measurableEquivRealProd.symm.measurableEmbedding.measurableSet_image.mpr hs
  have hinj : InjOn (stockQ c) t := by
    intro z hz w hw he
    have hc0 : c≠0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
    have hr : (capRadius:ℂ)≠0 := Complex.ofReal_ne_zero.mpr capRadius_positive.ne'
    have h := mul_left_cancel₀ hr (mul_right_cancel₀ hc0 he)
    apply expDisk_injOn_strip _ _ h
    · obtain ⟨p,hp,rfl⟩ := hz; exact hstrip p hp
    · obtain ⟨p,hp,rfl⟩ := hw; exact hstrip p hp
  let D : ℂ→ℂ→L[ℝ]ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ ((2*(Real.pi:ℂ)*Complex.I)*stockQ c z)).restrictScalars ℝ
  have hD : ∀z∈t, HasFDerivWithinAt (stockQ c) (D z) t z :=
    fun z _ => ((stockQ_hasDerivAt c z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet (z:ℂ) : (D z).det = (2*Real.pi)^2*‖stockQ c z‖^2 := by
    simp [D,ContinuousLinearMap.det,LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]
    ring
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hD hinj
    (fun w => ENNReal.ofReal (centerWeight w)*g w)
  rw [image_image] at hh
  rw [hh,←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  apply setLIntegral_congr_fun hs
  intro p _hp
  dsimp only
  rw [hdet,abs_of_nonneg (by positivity),←mul_assoc,
    ←ENNReal.ofReal_mul (by positivity),mul_comm _ (centerWeight _)]
  change ENNReal.ofReal (centerWeight ((capRadius:ℂ)*expPhysical p*c)*
    ((2*Real.pi)^2*‖(capRadius:ℂ)*expPhysical p*c‖^2))*g _ = _
  rw [centerWeight_physical_pullback c hc p]

lemma expDisk_image_height_strip (v : ℝ) :
    expDisk '' {z:ℂ|z.re∈Ico (0:ℝ) 1 ∧ v<z.im} =
      {w:ℂ|w≠0 ∧ ‖w‖<Real.exp (-2*Real.pi*v)} := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨expDisk_ne_zero z,?_⟩
    rw [expDisk_norm]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hz.2 (by nlinarith [Real.pi_pos]))
  · intro hw
    have hr : w∈{w:ℂ|w≠0 ∧ ‖w‖<Real.exp (-2*Real.pi*v/1)} := by simpa using hw
    rw [←WP.V5.Local.ConformalWitness.CuspPuncturedDisk.qParam_image_halfPlane 1 zero_lt_one v] at hr
    obtain ⟨z,hz,he⟩ := hr
    change v<z.im at hz
    refine ⟨z-(⌊z.re⌋:ℂ),⟨?_,?_⟩,?_⟩
    · change 0≤z.re-(⌊z.re⌋:ℝ) ∧ z.re-(⌊z.re⌋:ℝ)<1
      rw [Int.self_sub_floor]
      exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    · simpa only [Complex.sub_im,Complex.intCast_im,sub_zero] using hz
    · have hh := WP.V5.Local.ConformalWitness.CuspPuncturedDisk.qParam_add_int_period
        1 one_ne_zero z (-⌊z.re⌋)
      have hp : expDisk (z-(⌊z.re⌋:ℂ))=expDisk z := by
        simpa only [expDisk,Int.cast_neg,Complex.ofReal_one,mul_one,sub_eq_add_neg] using hh
      exact hp.trans he

lemma stockQ_image_parameterStrip (c : ℂ) (hc : ‖c‖=1) :
    (fun p => stockQ c (Complex.measurableEquivRealProd.symm p)) ''
      parameterStrip fillCut (uniformHeight normInnerCut) =
      {w:ℂ|w≠0 ∧ ‖w‖<fillRadius} := by
  let Y := uniformHeight normInnerCut
  let v := uniformHeight fillCut-Y
  have hr : capRadius*Real.exp (-2*Real.pi*v)=fillRadius := by
    rw [show capRadius=Real.exp (-2*Real.pi*Y) from
      (WP.V5.Spectral.PositiveCuspDisk.physical_cut_radius normInnerCut normInnerCut_pos).symm,
      ←Real.exp_add]
    rw [show -2*Real.pi*Y + -2*Real.pi*v = -2*Real.pi*uniformHeight fillCut by dsimp [v];ring]
    exact WP.V5.Spectral.PositiveCuspDisk.physical_cut_radius fillCut fillCut_pos
  have him : Complex.measurableEquivRealProd.symm '' parameterStrip fillCut Y =
      {z:ℂ|z.re∈Ico (0:ℝ) 1 ∧ v<z.im} := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,by have hh:=hp.2;change uniformHeight fillCut<Y+p.2 at hh;dsimp [v];linarith⟩
    · intro hz
      refine ⟨Complex.measurableEquivRealProd z,⟨hz.1,?_⟩,
        Complex.measurableEquivRealProd.symm_apply_apply z⟩
      change uniformHeight fillCut<Y+z.im
      dsimp [v] at hz
      linarith [hz.2]
  have hc0 : c≠0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
  have hr0 : (capRadius:ℂ)≠0 := Complex.ofReal_ne_zero.mpr capRadius_positive.ne'
  change ((stockQ c) ∘ Complex.measurableEquivRealProd.symm) '' _ = _
  rw [show ((stockQ c) ∘ Complex.measurableEquivRealProd.symm) '' parameterStrip fillCut Y =
    stockQ c '' (Complex.measurableEquivRealProd.symm '' parameterStrip fillCut Y) by ext x;simp only [mem_image,Function.comp_apply];aesop,him]
  change ((fun w:ℂ => (capRadius:ℂ)*w*c) ∘ expDisk) '' _ = _
  rw [show ((fun w:ℂ => (capRadius:ℂ)*w*c) ∘ expDisk) '' _ =
    (fun w:ℂ => (capRadius:ℂ)*w*c) '' (expDisk '' {z:ℂ|z.re∈Ico (0:ℝ) 1 ∧ v<z.im}) by ext x;simp only [mem_image,Function.comp_apply];aesop,expDisk_image_height_strip]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨mul_ne_zero (mul_ne_zero hr0 hz.1) hc0,?_⟩
    rw [norm_mul,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le]
    exact (mul_lt_mul_of_pos_left hz.2 capRadius_positive).trans_eq hr
  · intro hw
    refine ⟨w/((capRadius:ℂ)*c),⟨div_ne_zero hw.1 (mul_ne_zero hr0 hc0),?_⟩,?_⟩
    · rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le,hc,mul_one,
        div_lt_iff₀ capRadius_positive,mul_comm]
      exact hw.2.trans_eq hr.symm
    · field_simp
end WP.V5.Spectral.FilledWeightArea
