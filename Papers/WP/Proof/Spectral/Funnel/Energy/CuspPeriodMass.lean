import Papers.WP.Proof.Spectral.Funnel.Energy.CuspModes
import Papers.WP.Proof.Geometry.ActualCuspArea
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Density
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The actual logarithmic cusp coordinates preserve the original area
integral with density exp(-r)/Y on their full period cell. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter Function
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem log_cusp_strip_area_map (Y : ℝ) (hY : 0<Y) :
    Measure.map (fun z : ℍ => (z.re,z.im)) ((volume : Measure ℍ).restrict (horoballStrip 1 Y)) =
      (((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Ioi Y))).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2)) := by
  have hxy : Measurable (fun z : ℍ => (z.re,z.im)) := by fun_prop
  rw [Measure.prod_restrict]
  ext T hT
  rw [Measure.map_apply hxy hT,Measure.restrict_apply (hxy hT),
    UpperHalfPlane.volume_eq_lintegral]
  have hImage : UpperHalfPlane.coe ''
      ((fun z : ℍ => (z.re,z.im)) ⁻¹' T ∩ horoballStrip 1 Y) =
      Complex.measurableEquivRealProd.symm '' (T ∩ ((Ico (0:ℝ) 1) ×ˢ Ioi Y)) := by
    ext z
    constructor
    · rintro ⟨w,⟨hw,hwS⟩,rfl⟩
      exact ⟨(w.re,w.im),⟨hw,hwS⟩,rfl⟩
    · rintro ⟨p,⟨hT',hS⟩,rfl⟩
      exact ⟨⟨⟨p.1,p.2⟩,hY.trans hS.2⟩,⟨hT',hS⟩,rfl⟩
  rw [hImage,←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    withDensity_apply _ hT,Measure.restrict_restrict hT]
  simp only [WP.Geometry.HyperbolicArea.density_eq_ofReal]
  rfl

/-- The full physical unit strip carries the exact flat area density
`1/y²` in its original horizontal and physical-height coordinates. -/
theorem original_unit_strip_height_measurePreserving (Y : ℝ) (hY : 0<Y) :
    MeasurePreserving (fun z : ℍ => (z.re,z.im)) ((volume : Measure ℍ).restrict (horoballStrip 1 Y))
      ((((volume : Measure ℝ).restrict (Ico 0 1)).prod (volume.restrict (Ioi Y))).withDensity
        (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2))) :=
  ⟨by fun_prop,log_cusp_strip_area_map Y hY⟩

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Integrate any original quotient function on a genuine embedded cusp
using the literal unit-period coordinate and hyperbolic area. -/
theorem actual_log_cusp_integral_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : ActualPDE.Surface Γ → E) (hMeas : Measurable h)
    (hInt : Integrable h (OrbitSurface.area Γ)) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    let a (r : ℝ) := (Y*Real.exp r)⁻¹ • ∫ t in Ico (0:ℝ) 1,
      h (OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY (r,t)))
    IntegrableOn a (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), a r) =
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        h p ∂OrbitSurface.area Γ := by
  dsimp only
  let T := horoballStrip 1 Y
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  let S := e '' T
  let F : ℝ × ℝ → ℍ := fun p => ⟨⟨p.1,max p.2 Y⟩,hY.trans_le (le_max_right _ _)⟩
  let W (p : ℝ × ℝ) := h (OrbitSurface.projection Γ (e (F p)))
  let μ₁ := (volume : Measure ℝ).restrict (Ico 0 1)
  let μ₂ := (volume : Measure ℝ).restrict (Ioi Y)
  let μ := μ₁.prod μ₂
  let D (p : ℝ × ℝ) := ENNReal.ofReal (1/p.2^2)
  have hT : MeasurableSet T := measurableSet_horoballStrip _ _
  have hS : MeasurableSet S := e.measurableEmbedding.measurableSet_image.mpr hT
  have hE0 : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have hE : MeasurePreserving e ((volume : Measure ℍ).restrict T) (volume.restrict S) := by
    refine ⟨e.measurable,?_⟩
    have he := e.measurableEmbedding.restrict_map (volume : Measure ℍ) S
    rw [hE0.map_eq,show e ⁻¹' S = T from Set.preimage_image_eq _ e.injective] at he
    exact he.symm
  have hP := OrbitSurface.measurePreserving_projection_area_restrict Γ hS hInj
  have hC := hP.comp hE
  have hIntT : IntegrableOn (fun z => h (OrbitSurface.projection Γ (e z))) T :=
    hC.integrable_comp_of_integrable hInt.integrableOn
  have hW : Measurable W := by
    have hF : Continuous F :=
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_fst.prodMk (continuous_snd.max continuous_const)))
    exact hMeas.comp ((OrbitSurface.measurable_projection Γ).comp (e.measurable.comp hF.measurable))
  let q (z : ℍ) := (z.re,z.im)
  have hQ : MeasurePreserving q (volume.restrict T) (μ.withDensity D) :=
    ⟨by dsimp only [q]; fun_prop,log_cusp_strip_area_map Y hY⟩
  have hEq (z : ℍ) (hz : z∈T) : W (q z) = h (OrbitSurface.projection Γ (e z)) := by
    have hz₀ : Y<z.im := hz.2
    have he : F (q z)=z := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · change max z.im Y=z.im
        exact max_eq_left hz₀.le
    exact congrArg (fun x => h (OrbitSurface.projection Γ (e x))) he
  have hWq : IntegrableOn (W ∘ q) T := hIntT.congr_fun (fun z hz => (hEq z hz).symm) hT
  have hWμ : Integrable W (μ.withDensity D) :=
    (hQ.integrable_comp hW.aestronglyMeasurable).mp hWq
  have hD : Measurable D := by dsimp [D]; fun_prop
  have hWin : Integrable (fun p : ℝ × ℝ => (1/p.2^2) • W p) μ := by
    have hh := (integrable_withDensity_iff_integrable_smul' hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hWμ
    have hNonneg (p : ℝ × ℝ) : 0≤1/p.2^2 := by positivity
    simpa only [D,ENNReal.toReal_ofReal (hNonneg _)] using hh
  let G (y : ℝ) := (1/y^2) • ∫ t, W (t,y) ∂μ₁
  have hG : IntegrableOn G (Ioi Y) := by
    have hh := hWin.integral_prod_right
    simp_rw [integral_smul] at hh
    exact hh
  have hStep : (∫ y in Ioi Y, G y) =
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        h p ∂OrbitSurface.area Γ := by
    calc
      _ = ∫ p, (1/p.2^2) • W p ∂μ := by
        rw [←integral_prod_swap]
        change (∫ y in Ioi Y, G y) =
          ∫ z, (((fun p : ℝ × ℝ => (1/p.2^2) • W p) ∘ Prod.swap) z) ∂μ₂.prod μ₁
        rw [integral_prod _ hWin.swap]
        simp_rw [Function.comp_apply,Prod.swap_prod_mk,integral_smul]
        rfl
      _ = ∫ p, W p ∂μ.withDensity D := by
        rw [integral_withDensity_eq_integral_toReal_smul hD
           (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        have hNonneg (p : ℝ × ℝ) : 0≤1/p.2^2 := by positivity
        simp only [D,ENNReal.toReal_ofReal (hNonneg _)]
      _ = ∫ z in T, W (q z) := by
        rw [←hQ.map_eq,integral_map hQ.measurable.aemeasurable hW.aestronglyMeasurable]
      _ = ∫ z in T, h (OrbitSurface.projection Γ (e z)) :=
        setIntegral_congr_fun hT hEq
      _ = _ := by
        change (∫ z, h ((OrbitSurface.projection Γ ∘ e) z) ∂volume.restrict T) =
          ∫ p, h p ∂(OrbitSurface.area Γ).restrict (OrbitSurface.projection Γ '' S)
        rw [←hC.map_eq]
        apply (integral_map hC.measurable.aemeasurable _).symm
        rw [hC.map_eq]
        exact hInt.integrableOn.aestronglyMeasurable
  let L (r : ℝ) := Y*Real.exp r
  have hL (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      HasDerivWithinAt L (L r) (Ioi 0) r := ((Real.hasDerivAt_exp r).const_mul Y).hasDerivWithinAt
  have hLi : StrictMono L := fun x y hxy => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hxy) hY
  have hImg : L '' Ioi (0:ℝ) = Ioi Y := by
    ext y
    constructor
    · rintro ⟨r,hr,rfl⟩
      change Y<L r
      simpa only [L,Real.exp_zero,mul_one] using hLi (show 0<r from hr)
    · intro hy
      have hy' : 1<y/Y := (lt_div_iff₀ hY).mpr (by simpa only [one_mul] using (show Y<y from hy))
      refine ⟨Real.log (y/Y),Real.log_pos hy',?_⟩
      dsimp only [L]
      rw [Real.exp_log (zero_lt_one.trans hy')]
      field_simp
  have hWeight (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      |L r| • G (L r) = (Y*Real.exp r)⁻¹ •
         ∫ t in Ico (0:ℝ) 1, h (OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY (r,t))) := by
    have hYr : Y<L r := by
      simpa only [L,Real.exp_zero,mul_one] using hLi (show 0<r from hr)
    have hLR : 0<L r := hY.trans hYr
    have heq (t : ℝ) : W (t,L r) = h (OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY (r,t))) := by
      have hp : F (t,L r) = logarithmicCuspPoint Y hY (r,t) := by
        apply UpperHalfPlane.ext
        apply Complex.ext
        · rfl
        · change max (L r) Y=L r
          exact max_eq_left hYr.le
      simp only [W,hp,e,Homeomorph.smul_apply]
    dsimp only [G]
    rw [abs_of_pos hLR,smul_smul,show L r*(1/(L r)^2)=(L r)⁻¹ by
      field_simp [hLR.ne']]
    simp only [heq,μ₁,L]
  have hG' : IntegrableOn G (L '' Ioi (0:ℝ)) := hImg.symm ▸ hG
  refine ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hL
    hLi.injective.injOn G).mp hG').congr_fun hWeight measurableSet_Ioi,?_⟩
  have hSub := integral_image_eq_integral_abs_deriv_smul (f:=L) (f':=L)
    measurableSet_Ioi hL hLi.injective.injOn G
  rw [hImg] at hSub
  exact (setIntegral_congr_fun measurableSet_Ioi hWeight).symm.trans (hSub.symm.trans hStep)

/-- The full physical mass of an original embedded period-one cusp is
the integral of the angular trace mass weighted by its circumference. -/
theorem actual_log_cusp_square_mass_of_continuous (u : ActualPDE.Surface Γ → ℂ)
    (hCont : Continuous u) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    let a (r : ℝ) := (Y*Real.exp r)⁻¹ *
      ∫ t in Ico (0:ℝ) 1, ‖actualLogCuspPullback Γ u P Y hY (r,t)‖^2
    IntegrableOn a (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), a r) =
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ := by
  let h := fun p : ActualPDE.Surface Γ => ‖u p‖^2
  have hMeas : Measurable h := (hCont.norm.pow 2).measurable
  have hInt : Integrable h (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  simpa only [actualLogCuspPullback,smul_eq_mul,h] using
    actual_log_cusp_integral_of_integrable Γ h hMeas hInt P Y hY hInj

/-- The full physical mass of an original embedded period-one cusp is
the integral of the angular trace mass weighted by its circumference. -/
theorem actual_log_cusp_square_mass (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) :
    let a (r : ℝ) := (Y*Real.exp r)⁻¹ *
      ∫ t in Ico (0:ℝ) 1, ‖actualLogCuspPullback Γ u P Y hY (r,t)‖^2
    IntegrableOn a (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), a r) =
      ∫ p in OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y),
        ‖u p‖^2 ∂OrbitSurface.area Γ :=
  actual_log_cusp_square_mass_of_continuous Γ u
    (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))) hu.2 P Y hY hInj

end WP.V5.Spectral.FunnelModes
