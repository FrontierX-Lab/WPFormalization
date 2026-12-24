import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingCuspGraph
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Measurable original cusp profiles and pairings across a physical
height band, including an actual hard height cutoff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Spectral.FunnelModes

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

theorem original_native_tail_projection_strip (j : Fin C.count) :
    range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) =
      OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 (C.height j)) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    let z := Cusps.upperPoint q.val.1 ⟨q.val.2,(C.height_pos j).trans q.property.2⟩
    refine ⟨C.scaling j • z,⟨z,?_,rfl⟩,rfl⟩
    change z.re∈Ico (0:ℝ) 1 ∧ C.height j<z.im
    simpa [z,Cusps.upperPoint] using q.property
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨⟨(z.re,z.im),⟨hz.1,hz.2⟩⟩,?_⟩
    have he : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩=z := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [Cusps.upperPoint]
    change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩) = _
    rw [he]


/-- Every measurable original physical height profile vanishing below a
strictly interior altitude gives a measurable function on the same quotient. -/
theorem original_cusp_profile_measurable (j : Fin C.count) (d : ℝ→ℂ)
    (hd : Measurable d) {a : ℝ} (ha : C.height j<a) (h₀ : ∀ y≤a,d y=0) :
    Measurable (cuspProfile Γ C j d) := by
  let Y := horoballStrip 1 (C.height j)
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul (C.scaling j)
  let P : ℍ → Q := OrbitSurface.projection Γ ∘ e
  let u (z : Y) : ℂ := d z.val.im
  have hY : MeasurableSet Y := measurableSet_horoballStrip _ _
  have hP : Continuous P := (OrbitSurface.continuous_projection Γ).comp e.continuous
  have hI : InjOn P Y :=
    (original_atlas_strip_injOn Γ C j le_rfl).comp (e.injective.injOn) (mapsTo_image _ _)
  have hB : MeasurableEmbedding (Y.domRestrict P) :=
    ContinuousOn.measurableEmbedding hY hP.continuousOn hI
  have hMeas := hB.measurable_extend
    (show Measurable u from hd.comp (UpperHalfPlane.continuous_im.measurable.comp measurable_subtype_coe))
    (measurable_const : Measurable fun _ : Q => (0:ℂ))
  have hEq : Function.extend (Y.domRestrict P) u (fun _ => 0)=cuspProfile Γ C j d := by
    funext q
    by_cases hq : q∈range (Y.domRestrict P)
    · obtain ⟨z,rfl⟩ := hq
      rw [hB.injective.extend_apply]
      let w : ℍ := z.val
      have hW : Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩=w := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [Cusps.upperPoint]
      change d w.im=cuspProfile Γ C j d (OrbitSurface.projection Γ (C.scaling j • w))
      rw [show OrbitSurface.projection Γ (C.scaling j • w) =
        Cusps.horocyclePoint Γ (C.scaling j) w.re ⟨w.im,w.im_pos⟩ by
        exact congrArg (fun z : ℍ => OrbitSurface.projection Γ (C.scaling j • z)) hW.symm]
      exact (cuspProfile_deep_horocycle Γ C j d ha h₀ w.re ⟨w.im,w.im_pos⟩ z.property.2).symm
    · rw [Function.extend_apply' u (fun _ => 0) q hq]
      symm
      apply cuspProfile_zero_of_outside_native_tail Γ C j d ha h₀
      rw [original_native_tail_projection_strip Γ C j]
      rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact hq ⟨⟨z,hz⟩,rfl⟩
  exact hEq ▸ hMeas

/-- An original measurable cusp band profile belongs to the actual surface
L² whenever its literal radial profile is bounded. -/
theorem original_cusp_profile_memLp_of_bound [IsFiniteMeasure μ]
    (j : Fin C.count) (d : ℝ→ℂ) (hd : Measurable d)
    {a M : ℝ} (ha : C.height j<a) (h₀ : ∀ y≤a,d y=0) (hM₀ : 0≤M)
    (hM : ∀ y, ‖d y‖≤M) :
    MemLp (cuspProfile Γ C j d) 2 μ := by
  apply MemLp.of_bound (original_cusp_profile_measurable Γ C j d hd ha h₀).aestronglyMeasurable M
  apply Eventually.of_forall
  intro q
  by_cases hq : q∈range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j))
  · obtain ⟨z,rfl⟩ := hq
    change ‖cuspProfile Γ C j d (Cusps.horocyclePoint Γ (C.scaling j) z.val.1
      ⟨z.val.2,(C.height_pos j).trans z.property.2⟩)‖≤M
    rw [cuspProfile_deep_horocycle Γ C j d ha h₀ _ _ z.property.2]
    exact hM _
  · rw [cuspProfile_zero_of_outside_native_tail Γ C j d ha h₀ q hq,norm_zero]
    exact hM₀

/-- Physical band pairing against a measurable graph representative on the
actual period is its angular mean paired with the given radial band. -/
theorem original_physical_cusp_inner_measurable_band_mean
    (j : Fin C.count) {T : ℝ} (hNativeT : C.height j<T)
    (w F : V) (u : Q→ℂ) (hu : Measurable u) (huAe : u=ᵐ[μ] (w : Q→ℂ))
    (d : ℝ→ℂ) (hd : Measurable d) (hZero : ∀ y∉Icc T (T+1),d y=0)
    (hF : (F : Q→ℂ) =ᵐ[μ] cuspProfile Γ C j d)
    (m : ℝ→ℂ)
    (hMean : ∀ (y : ℝ) (hy : y∈Icc T (T+1)),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling j) t
        ⟨y,(C.height_pos j).trans (hNativeT.trans_le hy.1)⟩))=m y) :
    ⟪w,F⟫_ℂ=∫ y in Icc T (T+1),conj (m y)*d y*((1/y^2:ℝ):ℂ) := by
  let a := C.height j
  have ha : 0<a := C.height_pos j
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul (C.scaling j)
  let Y := horoballStrip 1 a
  let B := OrbitSurface.projection Γ '' (e '' Y)
  let f := cuspProfile Γ C j d
  let g (p : Q) := conj (u p)*f p
  have h₀ (y : ℝ) (hy : y≤(a+T)/2) : d y=0 :=
    hZero y (fun hI => (not_le_of_gt (show y<T by linarith [show a<T from hNativeT])) hI.1)
  have hMid : C.height j<(a+T)/2 := by change a<(a+T)/2; linarith [show a<T from hNativeT]
  have hfMeas := original_cusp_profile_measurable Γ C j d hd hMid h₀
  have hAe : (fun p : Q => ⟪w p,F p⟫_ℂ)=ᵐ[μ] g := by
    filter_upwards [huAe,hF] with p hp hf
    simp only [RCLike.inner_apply,g,←hp,hf,mul_comm,f]
  have hg : Integrable g μ := (MeasureTheory.L2.integrable_inner w F).congr hAe
  have hgSupp (p : Q) (hp : p∉B) : g p=0 := by
    have h := cuspProfile_zero_of_outside_native_tail Γ C j d hMid h₀ p (by
      rw [original_native_tail_projection_strip Γ C j]; exact hp)
    change conj (u p)*cuspProfile Γ C j d p=0
    rw [h,mul_zero]
  have hgMeas : Measurable g := (Complex.continuous_conj.measurable.comp hu).mul hfMeas
  let μx := (volume : Measure ℝ).restrict (Ico 0 1)
  let μy := (volume : Measure ℝ).restrict (Ioi a)
  let R (p : ℝ×ℝ) := ENNReal.ofReal (1/p.2^2)
  let Z (p : ℝ×ℝ) : ℍ := ⟨⟨p.1,max p.2 a⟩,ha.trans_le (le_max_right _ _)⟩
  let U (p : ℝ×ℝ) := g (OrbitSurface.projection Γ (e (Z p)))
  let coord (z : ℍ) := (z.re,z.im)
  have hY : MeasurableSet Y := measurableSet_horoballStrip _ _
  have hS : MeasurableSet (e '' Y) := e.measurableEmbedding.measurableSet_image.mpr hY
  have hinj : InjOn (OrbitSurface.projection Γ) (e '' Y) := original_atlas_strip_injOn Γ C j le_rfl
  have he₀ : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (C.scaling j)) volume
  have he : MeasurePreserving e (volume.restrict Y) (volume.restrict (e '' Y)) := by
    refine ⟨e.measurable,?_⟩
    have h := e.measurableEmbedding.restrict_map (volume : Measure ℍ) (e '' Y)
    rw [he₀.map_eq,Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  have hP := (OrbitSurface.measurePreserving_projection_area_restrict Γ hS hinj).comp he
  have hc := original_unit_strip_height_measurePreserving a ha
  have hZ : Continuous Z := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk (continuous_snd.max continuous_const)))
  have hU : Measurable U := hgMeas.comp ((OrbitSurface.measurable_projection Γ).comp
    (e.measurable.comp hZ.measurable))
  have hEq (z : ℍ) (hz : z∈Y) : U (coord z)=g ((OrbitSurface.projection Γ ∘ e) z) := by
    have h : Z (coord z)=z := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · exact max_eq_left hz.2.le
    simp only [U,h,Function.comp_apply]
  have hInt : IntegrableOn (U ∘ coord) Y := by
    have hJ : IntegrableOn (g ∘ (OrbitSurface.projection Γ ∘ e)) Y :=
      hP.integrable_comp_of_integrable hg.integrableOn
    exact hJ.congr_fun (fun z hz => (hEq z hz).symm) hY
  have hUd : Integrable U ((μx.prod μy).withDensity R) := (hc.integrable_comp hU.aestronglyMeasurable).mp hInt
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hNonneg (p : ℝ×ℝ) : 0≤1/p.2^2 := by positivity
  have hUw : Integrable (fun p : ℝ×ℝ => (1/p.2^2) • U p) (μx.prod μy) := by
    simpa only [R,ENNReal.toReal_ofReal (hNonneg _)] using
      (integrable_withDensity_iff_integrable_smul' hR (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hUd
  have hNative : (∫ p,g p ∂μ)=∫ y in Ioi a,(1/y^2) • ∫ t,U (t,y) ∂μx := by
    calc
      _ = ∫ p in B,g p ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hgSupp).symm
      _ = ∫ z in Y,g ((OrbitSurface.projection Γ ∘ e) z) := by
        rw [←hP.map_eq]
        apply integral_map hP.measurable.aemeasurable
        rw [hP.map_eq]
        exact hg.integrableOn.aestronglyMeasurable
      _ = ∫ z in Y,U (coord z) := (setIntegral_congr_fun hY hEq).symm
      _ = ∫ p,U p ∂(μx.prod μy).withDensity R := by
        rw [←hc.map_eq,integral_map hc.measurable.aemeasurable hU.aestronglyMeasurable]
      _ = ∫ p,(1/p.2^2) • U p ∂μx.prod μy := by
        rw [integral_withDensity_eq_integral_toReal_smul hR
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [R,ENNReal.toReal_ofReal (hNonneg _)]
      _ = _ := by
        rw [←integral_prod_swap]
        change (∫ z, (((fun p : ℝ×ℝ => (1/p.2^2) • U p) ∘ Prod.swap) z) ∂μy.prod μx)=_
        rw [integral_prod _ hUw.swap]
        simp_rw [Function.comp_apply,Prod.swap_prod_mk,integral_smul]
        rfl
  have hAt (y : ℝ) (hy : a<y) :
      (1/y^2) • (∫ t,U (t,y) ∂μx) = conj (m y)*d y*((1/y^2:ℝ):ℂ) := by
    let yy : {y : ℝ // 0<y} := ⟨y,ha.trans hy⟩
    have hPt (t : ℝ) : U (t,y) = conj (u (Cusps.horocyclePoint Γ (C.scaling j) t yy)) * d y := by
      have h : Z (t,y)=Cusps.upperPoint t yy := by
        apply UpperHalfPlane.ext
        apply Complex.ext <;> simp [Z,yy,Cusps.upperPoint,max_eq_left hy.le]
      change g (OrbitSurface.projection Γ (e (Z (t,y)))) = _
      rw [h]
      change conj (u (Cusps.horocyclePoint Γ (C.scaling j) t yy))*
        cuspProfile Γ C j d (Cusps.horocyclePoint Γ (C.scaling j) t yy) = _
      rw [cuspProfile_deep_horocycle Γ C j d hMid h₀ t yy hy]
    simp_rw [hPt]
    by_cases hBand : y∈Icc T (T+1)
    · rw [integral_mul_const,integral_conj,show μx=volume.restrict (Icc (0:ℝ) 1) from
        restrict_Ico_eq_restrict_Icc,show yy=⟨y,(C.height_pos j).trans (hNativeT.trans_le hBand.1)⟩ from rfl,
        hMean y hBand,Complex.real_smul]
      ring
    · simp [hZero y hBand]
  rw [MeasureTheory.L2.inner_def,integral_congr_ae hAe,hNative]
  calc
    _ = ∫ y in Ioi a, conj (m y)*d y*((1/y^2:ℝ):ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi hAt
    _ = ∫ y in Icc T (T+1), conj (m y)*d y*((1/y^2:ℝ):ℂ) := by
      symm
      rw [←Measure.restrict_restrict_of_subset (show Icc T (T+1)⊆Ioi a from
        fun y hy => lt_of_lt_of_le hNativeT hy.1)]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [hZero y hy]

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
