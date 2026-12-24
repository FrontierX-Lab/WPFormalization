import Papers.WP.Proof.Spectral.ActualCuspExclusion.Hardy
import Papers.WP.Proof.Analysis.CuspHardy.CyclicCuspHardyStrip
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct

/-! The actual quarter energy estimate on a complete quotient admitting a
vertical height strip, including the trivial and parabolic cyclic quotients. -/

noncomputable section
set_option autoImplicit false

open Set Filter Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspRadialEnergy WP.V5.Spectral.CuspHardy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (P : SL(2, ℝ))

private theorem actual_vertical_strip_integral
    {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) (hPos : ∀ p ∈ D, 0 < (p : ℝ × ℝ).2)
    (hInj : InjOn (OrbitSurface.projection Γ) ((fun p => P • physicalPoint 0 p) '' D))
    (g : OrbitSurface Γ → ℝ) (hg : Measurable g) (hI : Integrable g (OrbitSurface.area Γ))
    (h₀ : ∀ q, 0 ≤ g q) :
    let F := actualUnitCuspHeightProjection Γ P
    let d (p : ℝ × ℝ) := (1 / p.2 ^ 2) * g (F p)
    IntegrableOn d D (volume.prod volume) ∧
      (∫ q in F '' D, g q ∂OrbitSurface.area Γ) = ∫ p in D, d p ∂volume.prod volume := by
  intro F d
  let m (p : ℝ × ℝ) : ℍ := P • physicalPoint 0 p
  let w (p : ℝ × ℝ) := ENNReal.ofReal (1 / p.2 ^ 2)
  have hw : Measurable w := by fun_prop
  have hf : Measurable F := measurable_actualUnitCuspHeightProjection Γ P
  have hArea {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hSD : S ⊆ D) :
      OrbitSurface.area Γ (F '' S) = ∫⁻ p in S, w p := by
    have hPos' (p : ℝ × ℝ) (hp : p ∈ S) : 0 < 0 + p.2 := by
      simpa only [zero_add] using hPos p (hSD hp)
    have hm : MeasurableSet (m '' S) := by
      rw [show m '' S = (fun z : ℍ => P • z) '' (physicalPoint 0 '' S) from (image_image _ _ _).symm]
      exact (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
        (physicalPoint_image_measurable 0 hS hPos')
    rw [show F '' S = OrbitSurface.projection Γ '' (m '' S) from
      (image_image (OrbitSurface.projection Γ) m S).symm]
    rw [OrbitSurface.area_image Γ hm (hInj.mono (image_mono hSD))]
    simpa only [w, zero_add] using volume_image_framedPoint P 0 hS hPos'
  have hMP : MeasurePreserving F (((volume : Measure (ℝ × ℝ)).withDensity w).restrict D)
      ((OrbitSurface.area Γ).restrict (F '' D)) := by
    refine ⟨hf, Measure.ext fun t ht => ?_⟩
    rw [Measure.map_apply hf ht, Measure.restrict_apply (hf ht),
      withDensity_apply _ ((hf ht).inter hD), Measure.restrict_apply ht]
    rw [← hArea ((hf ht).inter hD) inter_subset_right, image_preimage_inter]
  have hEq := (hMP.lintegral_comp hg.ennreal_ofReal).symm.trans
    (setLIntegral_withDensity_eq_setLIntegral_mul (volume : Measure (ℝ × ℝ))
      hw (hg.ennreal_ofReal.comp hf) hD)
  rw [Measure.volume_eq_prod ℝ ℝ] at hEq
  change (∫⁻ q in F '' D, ENNReal.ofReal (g q) ∂OrbitSurface.area Γ) =
    ∫⁻ p in D, w p * ENNReal.ofReal (g (F p)) ∂volume.prod volume at hEq
  have hG := hI.mono_measure (Measure.restrict_le_self (s := F '' D))
  have hdM : Measurable d := Measurable.mul (by fun_prop) (hg.comp hf)
  have hd₀ (p : ℝ × ℝ) : 0 ≤ d p := mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (h₀ _)
  have hId (p : ℝ × ℝ) : ENNReal.ofReal (d p) = w p * ENNReal.ofReal (g (F p)) :=
    ENNReal.ofReal_mul (div_nonneg zero_le_one (sq_nonneg _))
  have hd : IntegrableOn d D (volume.prod volume) := by
    refine ⟨hdM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hd₀)).mpr ?_⟩
    simp only [hId]
    rw [← hEq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h₀)).mp hG.2
  refine ⟨hd, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h₀) hG.1,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hd₀) hd.1]
  simpa only [hId] using congrArg ENNReal.toReal hEq

/-- Sharp actual quotient Rayleigh bound under exact physical strip coverage,
injectivity and the globally descended positive height. -/
theorem actual_vertical_strip_compact_rayleigh_quarter
    (X : Set ℝ) (hX : MeasurableSet X)
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((fun p => P • physicalPoint 0 p) '' (X ×ˢ Ioi (0 : ℝ))))
    (height : OrbitSurface Γ → ℝ) (hHeight : Continuous height) (hHeightPos : ∀ q, 0 < height q)
    (hCoord : ∀ p ∈ X ×ˢ Ioi (0 : ℝ), height (actualUnitCuspHeightProjection Γ P p) = p.2)
    (hCover : actualUnitCuspHeightProjection Γ P '' (X ×ˢ Ioi (0 : ℝ)) = univ)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huK : HasCompactSupport u) :
    let hu₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet :=
      hu.1.of_le (by simp)
    (1 / 4 : ℝ) * (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      ∫ q, complexSurfaceGradientDensity Γ u hu₁ q ∂OrbitSurface.area Γ := by
  intro hu₁
  let Q := OrbitSurface.projection Γ UpperHalfPlane.I
  let K := insert Q (tsupport u)
  have hK : IsCompact K := huK.isCompact.insert Q
  obtain ⟨q₀, _, hMin⟩ := hK.exists_isMinOn (insert_nonempty _ _) hHeight.continuousOn
  let a := height q₀ / 4
  have ha : 0 < a := div_pos (hHeightPos q₀) (by norm_num)
  have hTiny : 2 * a < height q₀ := by dsimp [a]; linarith [hHeightPos q₀]
  let F := actualUnitCuspHeightProjection Γ P
  let f (p : ℝ × ℝ) := u (F p)
  let fp := radialDerivative Γ u P 0
  let m (q : OrbitSurface Γ) := ‖u q‖ ^ 2
  let e := complexSurfaceGradientDensity Γ u hu₁
  have huC : Continuous u := by
    refine (OrbitSurface.continuous_iff Γ u).mpr ?_
    exact (hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos)
  have hmI : Integrable m (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have he₀ (q : OrbitSurface Γ) : 0 ≤ e q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    dsimp only [e]
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have heZ (q : OrbitSurface Γ) (hq : q ∉ tsupport u) : e q = 0 :=
    ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ u hu₁ q hq
  have heK : HasCompactSupport e := huK.isCompact.of_isClosed_subset (isClosed_tsupport e)
    (closure_minimal (fun q hq => by_contra fun hn => hq (heZ q hn)) (isClosed_tsupport u))
  have heC := continuous_complexSurfaceGradientDensity Γ u hu₁
  have heI : Integrable e (OrbitSurface.area Γ) := heC.integrable_of_hasCompactSupport heK
  have hMfun : (fun p : ℝ × ℝ => (1 / p.2 ^ 2) * m (F p)) =
      (fun p : ℝ × ℝ => ‖f p‖ ^ 2 / p.2 ^ 2) := by
    funext p
    change (1 / p.2 ^ 2) * ‖f p‖ ^ 2 = ‖f p‖ ^ 2 / p.2 ^ 2
    rw [one_div, div_eq_inv_mul]
  have hMono (p : ℝ × ℝ) (hp : p ∈ X ×ˢ Ioi a) : p ∈ X ×ˢ Ioi (0 : ℝ) := ⟨hp.1, ha.trans hp.2⟩
  have hStrip {s : Set ℝ} (hs : MeasurableSet s) (hSub : s ⊆ Ioi (0 : ℝ))
      (g : OrbitSurface Γ → ℝ) (hg : Measurable g) (hi : Integrable g (OrbitSurface.area Γ))
      (h₀ : ∀ q, 0 ≤ g q) :=
    actual_vertical_strip_integral Γ P (hX.prod hs) (fun p hp => hSub hp.2)
      (hInj.mono (image_mono (prod_mono_right hSub))) g hg hi h₀
  have hBase := hStrip (s := Ioi a) measurableSet_Ioi (Ioi_subset_Ioi ha.le) m
    (huC.norm.pow 2).measurable hmI (fun _ => sq_nonneg _)
  have hEnd := hStrip (s := Ioi (2 * a)) measurableSet_Ioi (Ioi_subset_Ioi (by positivity)) m
    (huC.norm.pow 2).measurable hmI (fun _ => sq_nonneg _)
  have hE := hStrip (s := Ioi a) measurableSet_Ioi (Ioi_subset_Ioi ha.le) e heC.measurable heI he₀
  dsimp only at hBase hEnd hE
  rw [hMfun] at hBase hEnd
  have hDU : ContinuousOn fp {p : ℝ × ℝ | 0 < (0 : ℝ) + p.2} :=
    radialDerivative_continuousOn Γ u P 0 hu₁
  have hD (x y : ℝ) (hy : a ≤ y) : HasDerivAt (fun t : ℝ => f (x,t)) (fp (x,y)) y :=
    actual_radial_hasDerivAt Γ u P 0 x y (by simpa using ha.trans_le hy) hu₁
  have hCD (x : ℝ) : ContinuousOn (fun y : ℝ => fp (x,y)) (Ici a) :=
    hDU.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => by
      change 0 < (0 : ℝ) + y
      simpa using ha.trans_le hy)
  have hDom (p : ℝ × ℝ) (hp : p ∈ X ×ˢ Ioi a) :
      ‖fp p‖ ^ 2 ≤ (1 / p.2 ^ 2) * e (F p) := by
    have h := radial_energy_le_gradient Γ u P 0 p (by simpa using ha.trans hp.2) hu₁
    simpa only [e, F, zero_add, actualUnitCuspHeightProjection] using h
  have hFp : IntegrableOn (fun p : ℝ × ℝ => ‖fp p‖ ^ 2) (X ×ˢ Ioi a) (volume.prod volume) := by
    apply hE.1.mono'
    · apply ((hDU.norm.pow 2).mono ?_).aestronglyMeasurable (hX.prod measurableSet_Ioi)
      intro p hp
      have hy : 0 < p.2 := ha.trans hp.2
      simpa using hy
    · filter_upwards [ae_restrict_mem (hX.prod measurableSet_Ioi)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖fp p‖))]
      exact hDom p hp
  have hEbound : (∫ p in X ×ˢ Ioi a, ‖fp p‖ ^ 2 ∂volume.prod volume) ≤
      ∫ q, e q ∂OrbitSurface.area Γ := by
    refine (show _ ≤ ∫ q in F '' (X ×ˢ Ioi a), e q ∂OrbitSurface.area Γ from ?_).trans
      (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he₀) heI)
    rw [hE.2]
    exact integral_mono_ae hFp hE.1 ((ae_restrict_mem (hX.prod measurableSet_Ioi)).mono hDom)
  have hSmall : ∫ p in X ×ˢ Ioc a (2 * a), ‖f p‖ ^ 2 / p.2 ^ 2 ∂volume.prod volume = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (hX.prod measurableSet_Ioc)] with p hp
    have hZ : f p = 0 := by
      change u (F p) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hSupp
      have h := hMin (show F p ∈ K from mem_insert_of_mem _ hSupp)
      change height q₀ ≤ height (F p) at h
      rw [hCoord p (hMono p ⟨hp.1, hp.2.1⟩)] at h
      exact (not_lt_of_ge h) (hp.2.2.trans_lt hTiny)
    simp [hZ]
  have hEndFull : (∫ q in F '' (X ×ˢ Ioi (2 * a)), m q ∂OrbitSurface.area Γ) =
      ∫ q, m q ∂OrbitSurface.area Γ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact Eventually.of_forall fun q hq => by
      have hZ : u q = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hSupp
        have h := hMin (show q ∈ K from mem_insert_of_mem _ hSupp)
        change height q₀ ≤ height q at h
        obtain ⟨p, hp, rfl⟩ : q ∈ F '' (X ×ˢ Ioi (0 : ℝ)) := hCover.symm ▸ mem_univ q
        rw [hCoord p hp] at h
        exact hq ⟨p, ⟨hp.1, hTiny.trans_le h⟩, rfl⟩
      simp [m, hZ]
  have hHardy := complex_cusp_hardy_on_horizontal_region_at_height X a ha f fp hD hCD hBase.1 hFp
  rw [hSmall, mul_zero, add_zero, ← hEnd.2, hEndFull] at hHardy
  linarith only [hHardy, hEbound]

end WP.V5.Spectral.Classical
