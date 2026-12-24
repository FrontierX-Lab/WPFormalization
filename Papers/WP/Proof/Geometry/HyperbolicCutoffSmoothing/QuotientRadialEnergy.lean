import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.QuotientAveraging
import Papers.WP.Proof.Spectral.OriginalWeakForm.DualEnergyLeWeak
import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.UpperAveraging
import Papers.WP.Proof.Spectral.OriginalWeakForm.WeightedPlaneBochner
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Papers.WP.Proof.Spectral.OriginalWeakForm.PhysicalPlaneMeasure
import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Radial averaging preserves the integral of an upstairs density invariant
almost everywhere. In particular this applies to the physical squared norm
of an arbitrary distributional gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem density_mass_measurable (k : ℍ → ℍ → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (hSymm : ∀ p q, k p q = k q p)
    (hDeck : ∀ (γ : Γ) p q, k (γ • p) (γ • q) = k p q)
    (hUnit : ∀ p, (∫⁻ q, k p q) = 1) (g : ℍ → ℝ≥0∞) (hG : Measurable g)
    (hInv : ∀ γ : Γ, ∀ᵐ q : ℍ ∂volume, g (γ • q) = g q) :
    (∫⁻ p in OrbitSurface.fundamentalDomain Γ, ∫⁻ q, k p q * g q) =
      ∫⁻ q in OrbitSurface.fundamentalDomain Γ, g q := by
  let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
  let J (p q : ℍ) := ∑' γ : Γ, k p (γ • q)
  have hk' (p : ℍ) : Measurable (k p) := hk.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable (Function.uncurry J) := Measurable.tsum fun γ =>
    hk.comp (measurable_fst.prodMk ((measurable_const_smul γ).comp measurable_snd))
  have hSym (p q : ℍ) : J p q = J q p := by
    change (∑' γ : Γ, k p (γ • q)) = ∑' γ : Γ, k q (γ • p)
    calc
      _ = ∑' γ : Γ, k q (γ⁻¹ • p) := by
        congr 1
        funext γ
        rw [hSymm p (γ • q), ← hDeck γ q (γ⁻¹ • p), smul_inv_smul]
      _ = _ := (Equiv.inv Γ).tsum_eq (fun γ : Γ => k q (γ • p))
  have hNorm (p : ℍ) : (∫⁻ q, J p q ∂μ) = 1 := by
    have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'' (k p)
    have hTerm (γ : Γ) : AEMeasurable (fun q : ℍ => k p (γ • q)) μ :=
      ((hk' p).comp (measurable_const_smul γ)).aemeasurable
    change (∫⁻ q, k p q) = (∑' γ : Γ, ∫⁻ q, k p (γ • q) ∂μ) at h
    rw [← lintegral_tsum hTerm] at h
    change (∫⁻ q, k p q) = (∫⁻ q, J p q ∂μ) at h
    exact h.symm.trans (hUnit p)
  have hRead (p : ℍ) : (∫⁻ q, k p q * g q) = ∫⁻ q, J p q * g q ∂μ := by
    have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum''
      (fun q => k p q * g q)
    have hTerm (γ : Γ) :
        AEMeasurable (fun q : ℍ => k p (γ • q) * g (γ • q)) μ :=
      (((hk' p).mul hG).comp (measurable_const_smul γ)).aemeasurable
    change (∫⁻ q, k p q * g q) =
      (∑' γ : Γ, ∫⁻ q, k p (γ • q) * g (γ • q) ∂μ) at h
    rw [← lintegral_tsum hTerm] at h
    refine h.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hInv)] with q hq
    simp only [hq, J, ENNReal.tsum_mul_right]
  simp_rw [hRead]
  change (∫⁻ p, ∫⁻ q, J p q * g q ∂μ ∂μ) = ∫⁻ q, g q ∂μ
  rw [lintegral_lintegral_swap ((hJ.mul (hG.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun q => ?_
  calc
    _ = (∫⁻ p, J q p * g q ∂μ) := lintegral_congr fun p => by rw [hSym p q]
    _ = (∫⁻ p, J q p ∂μ) * g q :=
      lintegral_mul_const _ (hJ.comp (measurable_const.prodMk measurable_id))
    _ = _ := by rw [hNorm, one_mul]

theorem radial_mass (g : ℍ → ℝ≥0∞) (hg : AEMeasurable g volume)
    (hInv : ∀ γ : Γ, ∀ᵐ q : ℍ ∂volume, g (γ • q) = g q) :
    (∫⁻ p in OrbitSurface.fundamentalDomain Γ, ∫⁻ q, radialDensity p q * g q) =
      ∫⁻ q in OrbitSurface.fundamentalDomain Γ, g q := by
  have he := hg.ae_eq_mk
  have hi (γ : Γ) : ∀ᵐ q : ℍ ∂volume, hg.mk g (γ • q) = hg.mk g q := by
    have h := (OrbitSurface.measurePreserving_action Γ γ).quasiMeasurePreserving.ae he
    filter_upwards [h, hInv γ, he] with q h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃)
  have hn (p : ℍ) : (∫⁻ q, radialDensity p q) = 1 := by
    let := radialLaw_prob p
    have hK : (radialLaw p) univ = ∫⁻ q, radialDensity p q := by
      rw [radialLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [← hK, measure_univ]
  have hm := density_mass_measurable Γ radialDensity radialDensity_measurable radialDensity_symm
    (fun γ p q => congrArg ENNReal.ofReal (kernel_invariant γ.val p q)) hn _ hg.measurable_mk hi
  refine Eq.trans ?_ (hm.trans
    (lintegral_congr_ae (ae_restrict_of_ae he.symm)))
  refine lintegral_congr fun p => lintegral_congr_ae ?_
  filter_upwards [he] with q hq
  rw [hq]

def physicalDensity (gx gy : Plane → ℂ) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖normalizedWeakGradient gx gy z‖ ^ 2)

open WP.V5.Stage1.CriticalTrials

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem physicalDensity_measurable {f : OrbitSurface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ f gx gy) : AEMeasurable (physicalDensity gx gy) volume := by
  have ha (g : Plane → ℂ) (hg : LocallyIntegrableOn g upperPlane volume) :
      AEMeasurable (g ∘ planeCoordinates) volume := by
    have hM := hg.aestronglyMeasurable
    have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    have hA := upperHalfPlane_ae_of_plane_ae ((ae_restrict_iff' hO.measurableSet).mp hM.ae_eq_mk)
    have hm := hM.stronglyMeasurable_mk.measurable.comp
      measurableEmbedding_planeCoordinates.measurable
    exact hm.aemeasurable.congr (hA.mono fun z hz => (hz z.im_pos).symm)
  unfold physicalDensity
  simp_rw [norm_normalizedWeakGradient_sq]
  exact ((UpperHalfPlane.continuous_im.measurable.aemeasurable.pow_const 2).mul
    (((ha gx h.2.1).norm.pow_const 2).add ((ha gy h.2.2.1).norm.pow_const 2))).ennreal_ofReal

/-- No pointwise deck identity is assumed for a chosen weak representative. -/
theorem radial_mass_weak_gradient {f : OrbitSurface Γ → ℂ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ f gx gy) :
    (∫⁻ p in OrbitSurface.fundamentalDomain Γ,
      ∫⁻ q, radialDensity p q * physicalDensity gx gy q) = weakEnergy Γ f := by
  have hi (γ : Γ) : ∀ᵐ q : ℍ ∂volume,
      physicalDensity gx gy (γ • q) = physicalDensity gx gy q := by
    filter_upwards [original_weak_gradient_deck Γ h γ] with q hq
    unfold physicalDensity
    rw [← hq, LinearIsometry.norm_map]
  rw [radial_mass Γ _ (physicalDensity_measurable Γ h) hi, weakEnergy_eq_gradientEnergy Γ h]
  apply lintegral_congr
  intro p
  rw [physicalDensity, norm_normalizedWeakGradient_sq]
  rfl

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end

/- Differentiation of the compact radial kernel by horizontal translations
and positive dilations of the actual upper half-plane. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

abbrev toComplexPlane : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

def chartWeight (p w : Plane) : ℝ :=
  if 0 < w.2 then complexKernel (toComplexPlane p) (toComplexPlane w) / w.2 ^ 2 else 0

theorem chartWeight_actual (p w : ℍ) :
    chartWeight (planeCoordinates p) (planeCoordinates w) = kernel p w / w.im ^ 2 := by
  rw [chartWeight, ite_eq_left (show 0 < (planeCoordinates w).2 from w.im_pos),
    kernel_eq_complexKernel]
  rfl

theorem chartWeight_smooth :
    ContDiffOn ℝ ∞ (fun x : Plane × Plane => chartWeight x.1 x.2)
      (upperPlane ×ˢ upperPlane) := by
  have h := complexKernel_smooth.comp
    ((toComplexPlane.contDiff.comp contDiff_fst).prodMk
      (toComplexPlane.contDiff.comp contDiff_snd)).contDiffOn
    (show MapsTo (fun x : Plane × Plane => (toComplexPlane x.1, toComplexPlane x.2))
      (upperPlane ×ˢ upperPlane) (upper ×ˢ upper) from fun _ hx => ⟨hx.1, hx.2⟩)
  have hd : ContDiff ℝ ∞ (fun x : Plane × Plane => x.2.2 ^ 2) :=
    (contDiff_snd.comp contDiff_snd).pow 2
  refine (h.div hd.contDiffOn (fun x hx => pow_ne_zero _ (ne_of_gt hx.2))).congr ?_
  intro x hx
  rw [chartWeight, ite_eq_left (show 0 < x.2.2 from hx.2)]
  rfl

def coordWindow (z : ℍ) (r : ℝ) : Set Plane := planeCoordinates '' closedBall z r

theorem coordWindow_compact (z : ℍ) (r : ℝ) : IsCompact (coordWindow z r) :=
  (isCompact_closedBall z r).image (UpperHalfPlane.continuous_re.prodMk
    UpperHalfPlane.continuous_im)

theorem coordWindow_upper (z : ℍ) (r : ℝ) : coordWindow z r ⊆ upperPlane := by
  rintro _ ⟨w, _, rfl⟩
  exact w.im_pos

theorem chartWeight_support (z : ℍ) :
    tsupport (chartWeight (planeCoordinates z)) ⊆ coordWindow z 3 := by
  refine closure_minimal ?_ (coordWindow_compact _ _).isClosed
  intro w hw
  have hu : 0 < w.2 := by
    by_contra h
    exact hw (by rw [chartWeight, ite_eq_right h])
  let v : ℍ := ⟨toComplexPlane w, hu⟩
  refine ⟨v, kernel_support z (subset_tsupport _ ?_), rfl⟩
  intro hv
  apply hw
  change chartWeight (planeCoordinates z) (planeCoordinates v) = _
  rw [chartWeight_actual, hv, zero_div]

theorem chartWeight_test (z : ℍ) :
    ContDiff ℝ ∞ (chartWeight (planeCoordinates z)) ∧
    HasCompactSupport (chartWeight (planeCoordinates z)) ∧
    tsupport (chartWeight (planeCoordinates z)) ⊆ upperPlane := by
  have hs := chartWeight_support z
  have hu := hs.trans (coordWindow_upper z _)
  refine ⟨?_, (coordWindow_compact z _).of_isClosed_subset (isClosed_tsupport _) hs, hu⟩
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ upperPlane
  · have h := chartWeight_smooth.comp
      ((contDiff_const (c := planeCoordinates z)).prodMk contDiff_id).contDiffOn
      (show MapsTo (fun w : Plane => (planeCoordinates z, w)) upperPlane
        (upperPlane ×ˢ upperPlane) from fun _ hx => ⟨z.im_pos, hx⟩)
    exact (h w hw).contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hw)
  · have h : w ∉ tsupport (chartWeight (planeCoordinates z)) := mt (@hu w) hw
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

def affineField (a b : ℝ) (p : Plane) : Plane := (a + b * p.1, b * p.2)

def affinePath (a b : ℝ) (p : Plane) (t : ℝ) : Plane := p + t • affineField a b p

theorem affinePath_deriv (a b : ℝ) (p : Plane) :
    HasDerivAt (affinePath a b p) (affineField a b p) 0 := by
  unfold affinePath
  simpa only [one_smul, id_eq] using!
    ((hasDerivAt_id (0 : ℝ)).smul_const (affineField a b p)).const_add p

private lemma affinePhase (a b t : ℝ) (ht : 0 < 1 + t * b) (p w : Plane) :
    radialPhase (toComplexPlane (affinePath a b p t))
      (toComplexPlane (affinePath a b w t)) =
    radialPhase (toComplexPlane p) (toComplexPlane w) := by
  change 1 + ((p.1 + t * (a + b * p.1) - (w.1 + t * (a + b * w.1))) ^ 2 +
    (p.2 + t * (b * p.2) - (w.2 + t * (b * w.2))) ^ 2) /
    (2 * (p.2 + t * (b * p.2)) * (w.2 + t * (b * w.2))) =
      1 + ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2) / (2 * p.2 * w.2)
  have h (x y c : ℝ) : x + t * (c + b * x) - (y + t * (c + b * y)) =
      (1 + t * b) * (x - y) := by ring
  rw [h p.1 w.1 a, show p.2 + t * (b * p.2) - (w.2 + t * (b * w.2)) =
    (1 + t * b) * (p.2 - w.2) by ring,
    show 2 * (p.2 + t * (b * p.2)) * (w.2 + t * (b * w.2)) =
      (1 + t * b) ^ 2 * (2 * p.2 * w.2) by ring,
    mul_pow, mul_pow, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

theorem affineWeight (a b t : ℝ) (ht : 0 < 1 + t * b) (p w : Plane) (hw : w ∈ upperPlane) :
    (1 + t * b) ^ 2 * chartWeight (affinePath a b p t) (affinePath a b w t) =
      chartWeight p w := by
  have he : (affinePath a b w t).2 = (1 + t * b) * w.2 := by
    change w.2 + t * (b * w.2) = _
    ring
  rw [chartWeight, he, ite_eq_left (mul_pos ht hw), chartWeight, ite_eq_left (show 0 < w.2 from hw),
    complexKernel, complexKernel, affinePhase a b t ht, mul_pow]
  field_simp

def chartDifferential (p w : Plane) :=
  fderiv ℝ (fun x : Plane × Plane => chartWeight x.1 x.2) (p, w)

theorem chartWeight_deriv (p w : Plane) (hp : p ∈ upperPlane) (hw : w ∈ upperPlane) :
    HasFDerivAt (fun x : Plane × Plane => chartWeight x.1 x.2)
      (chartDifferential p w) (p, w) := by
  have ho : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  exact ((chartWeight_smooth _ ⟨hp, hw⟩).contDiffAt
    ((ho.prod ho).mem_nhds ⟨hp, hw⟩)).differentiableAt (by simp) |>.hasFDerivAt

theorem chartWeight_along_field (a b : ℝ) (p w : Plane) (hp : p ∈ upperPlane)
    (hw : w ∈ upperPlane) :
    2 * b * chartWeight p w +
      chartDifferential p w (affineField a b p, affineField a b w) = 0 := by
  have hpath := (affinePath_deriv a b p).prodMk (affinePath_deriv a b w)
  have hd := (chartWeight_deriv p w hp hw).comp_hasDerivAt_of_eq (0 : ℝ)
    hpath (by simp [affinePath])
  have hsc : HasDerivAt (fun t : ℝ => (1 + t * b) ^ 2) (2 * b) 0 := by
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 1).pow 2)
  have he : (fun t : ℝ => (1 + t * b) ^ 2 *
      chartWeight (affinePath a b p t) (affinePath a b w t)) =ᶠ[𝓝 0]
        (fun _ => chartWeight p w) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * b :=
      (isOpen_lt continuous_const (continuous_const.add
        (continuous_id.mul continuous_const))).mem_nhds (by simp)
    exact hpos.mono fun t ht => affineWeight a b t ht p w hw
  have hzero := (hasDerivAt_const (0 : ℝ) (chartWeight p w)).congr_of_eventuallyEq he
  have h := (hsc.mul hd).unique hzero
  simpa [Function.comp_apply, affinePath] using h

def affineTestX (a b : ℝ) (p w : Plane) := (a + b * w.1) * chartWeight p w

def affineTestY (b : ℝ) (p w : Plane) := (b * w.2) * chartWeight p w

theorem chartWeight_divergence (a b : ℝ) (p w : Plane) (hp : p ∈ upperPlane)
    (hw : w ∈ upperPlane) :
    chartDifferential p w (affineField a b p, 0) =
      -(testX (affineTestX a b p) w + testY (affineTestY b p) w) := by
  let D := chartDifferential p w
  have hw' : HasFDerivAt (chartWeight p) (D.comp (ContinuousLinearMap.inr ℝ Plane Plane)) w := by
    have hl : HasFDerivAt (fun x : Plane => (p, x)) (ContinuousLinearMap.inr ℝ Plane Plane) w := by
      simpa only [id_eq, ContinuousLinearMap.inr] using
        (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
    exact (chartWeight_deriv p w hp hw).comp w hl
  have hx := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul b).const_add a
  have hy := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul b
  have hs : (affineField a b p, affineField a b w) =
      (affineField a b p, (0 : Plane)) + (a + b * w.1) • ((0 : Plane), ((1, 0) : Plane)) +
        (b * w.2) • ((0 : Plane), ((0, 1) : Plane)) := by
    simp [affineField, Prod.smul_mk, Prod.mk_add_mk]
  have h := chartWeight_along_field a b p w hp hw
  rw [hs, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  unfold testX testY affineTestX affineTestY
  erw [(hx.mul hw').fderiv, (hy.mul hw').fderiv]
  change D (affineField a b p, 0) =
    -((a + b * w.1) * D (0, (1, 0)) + chartWeight p w * (b * 1) +
      (b * w.2 * D (0, (0, 1)) + chartWeight p w * (b * 1)))
  unfold D
  linarith

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace WP.Geometry.HyperbolicModel.CutoffSmoothing

open WP.V5.Stage1.FermiCollar.ClassicalTargets

abbrev leftInsert : Plane →L[ℝ] Plane × Plane := ContinuousLinearMap.inl ℝ Plane Plane

/-- Differentiate a compactly supported parameter integral in the first
variable. The weight only needs to be integrable on the fixed compact set. -/
theorem hasFDerivAt_integrable_chart_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V K : Set Plane} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : Plane → ℝ) (hg : IntegrableOn g K volume) (k : Plane × Plane → E)
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ V)) (x : Plane) (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ w in K, g w • k (z, w))
      (∫ w in K, g w • (fderiv ℝ k (x, w)).comp leftInsert) x := by
  let D : Plane × Plane → (Plane →L[ℝ] E) := fun p => (fderiv ℝ k p).comp leftInsert
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
    (hk.fderiv_of_isOpen (hU.prod hV) (by simp)).clm_comp contDiffOn_const
  have hSlice (z : Plane) (hz : z ∈ U) :
      IntegrableOn (fun w => g w • k (z, w)) K :=
    hg.smul_continuousOn (hk.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨hz, hKV hw⟩)) hK
  have hDSlice (z : Plane) (hz : z ∈ U) :
      IntegrableOn (fun w => g w • D (z, w)) K :=
    hg.smul_continuousOn (hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun w hw => ⟨hz, hKV hw⟩)) hK
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hClosed : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hC : ContinuousOn D (closedBall x (r / 2) ×ˢ K) :=
    hD.continuousOn.mono (fun p hp => ⟨hClosed hp.1, hKV hp.2⟩)
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x (r / 2)).prod hK).exists_bound_of_continuousOn hC
  have hInt (z : Plane) (hz : z ∈ U) : Integrable (fun w => g w • k (z, w)) (volume.restrict K) :=
    hSlice z hz
  have hNear : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hMeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun w => g w • k (z, w)) (volume.restrict K) :=
    hNear.mono (fun z hz => (hInt z hz).aestronglyMeasurable)
  have hDerMeas : AEStronglyMeasurable (fun w => g w • D (x, w)) (volume.restrict K) :=
    (hDSlice x hx).aestronglyMeasurable
  have hBound : ∀ᵐ w ∂volume.restrict K, ∀ z ∈ ball x (r / 2),
      ‖g w • D (z, w)‖ ≤ ‖g w‖ * M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    intro z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM (z, w) ⟨ball_subset_closedBall hz, hw⟩) (norm_nonneg _)
  have hBoundInt : Integrable (fun w => ‖g w‖ * M) (volume.restrict K) :=
    (show Integrable g (volume.restrict K) from hg).norm.mul_const M
  have hDeriv : ∀ᵐ w ∂volume.restrict K, ∀ z ∈ ball x (r / 2),
      HasFDerivAt (fun a => g w • k (a, w)) (g w • D (z, w)) z := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with w hw
    intro z hz
    have hp : (z, w) ∈ U ×ˢ V := ⟨hClosed (ball_subset_closedBall hz), hKV hw⟩
    have h := ((hk (z, w) hp).contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)
    have hLin : HasFDerivAt (fun a : Plane => (a, w)) leftInsert z := by
      simpa only [leftInsert, id_eq, ContinuousLinearMap.inl] using
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
    exact (h.hasFDerivAt.comp z hLin).const_smul (g w)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x (half_pos hr))
    hMeas (hInt x hx) hDerMeas hBound hBoundInt hDeriv

private theorem contDiffOn_integrable_chart_parameter_nat
    {U V K : Set Plane} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : Plane → ℝ) (hg : IntegrableOn g K volume) :
    ∀ n : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ∀ k : Plane × Plane → E, ContDiffOn ℝ ∞ k (U ×ˢ V) →
        ContDiffOn ℝ (n : ℕ∞ω) (fun z => ∫ w in K, g w • k (z, w)) U := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ k hk
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    have hd := hasFDerivAt_integrable_chart_parameter hU hV hK hKV g hg k hk x hx
    exact hd.continuousAt.continuousWithinAt
  | succ n ih =>
    intro E _ _ _ k hk
    let D : Plane × Plane → (Plane →L[ℝ] E) := fun p => (fderiv ℝ k p).comp leftInsert
    have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
      (hk.fderiv_of_isOpen (hU.prod hV) (by simp)).clm_comp contDiffOn_const
    have hDiff (x : Plane) (hx : x ∈ U) :=
      hasFDerivAt_integrable_chart_parameter hU hV hK hKV g hg k hk x hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hDiff x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (Plane →L[ℝ] E) D hD).congr fun x hx => (hDiff x hx).fderiv

/-- An integrable weight suffices for smooth parameter dependence in the plane chart. -/
theorem contDiffOn_integrable_chart_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V K : Set Plane} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (g : Plane → ℝ) (hg : IntegrableOn g K volume) (k : Plane × Plane → E)
    (hk : ContDiffOn ℝ ∞ k (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun z => ∫ w in K, g w • k (z, w)) U := by
  rw [contDiffOn_infty]
  exact fun n => contDiffOn_integrable_chart_parameter_nat hU hV hK hKV g hg n E k hk

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end

/- A locally integrable input on the plane can be differentiated after radial
averaging. Each local expression uses a fixed compact chart window. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped UpperHalfPlane Topology ContDiff
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

theorem upperPlane_open : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd

theorem planeCoordinates_open : IsOpenMap planeCoordinates :=
  Complex.equivRealProdCLM.isOpenMap.comp UpperHalfPlane.isOpenEmbedding_coe.isOpenMap

def chartAverage (g : Plane → ℝ) (p : Plane) := ∫ w, g w * chartWeight p w

theorem chartAverage_actual {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume)
    (p : ℍ) : chartAverage g (planeCoordinates p) = average (g ∘ planeCoordinates) p := by
  let F (w : Plane) := g w * chartWeight (planeCoordinates p) w
  have hF : AEStronglyMeasurable (fun x => (F x : ℂ)) (volume.restrict upperPlane) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.mul (chartWeight_test p).1.continuous.aestronglyMeasurable)
  have hs (x : Plane) (hx : x ∉ upperPlane) : (F x : ℂ) = 0 := by
    simp [F, chartWeight, show ¬0 < x.2 from hx]
  have h := integral_weighted_planeCoordinates hF hs
  have he (w : ℍ) : w.im ^ 2 • (F (planeCoordinates w) : ℂ) =
      ((kernel p w * g (planeCoordinates w) : ℝ) : ℂ) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    unfold F
    rw [chartWeight_actual]
    have := w.im_pos
    field_simp
  simp_rw [he, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h.symm

theorem chartAverage_local (g : Plane → ℝ) (z : ℍ) :
    chartAverage g =ᶠ[𝓝 (planeCoordinates z)]
      (fun p => ∫ w in coordWindow z 4, g w • chartWeight p w) := by
  have ho := planeCoordinates_open (ball z 1) isOpen_ball
  filter_upwards [ho.mem_nhds (mem_image_of_mem _ (mem_ball_self (by norm_num)))]
  rintro _ ⟨p, hp, rfl⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro w hw
  have hn : w ∉ tsupport (chartWeight (planeCoordinates p)) := by
    intro h
    obtain ⟨v, hv, rfl⟩ := chartWeight_support p h
    apply hw
    refine ⟨v, mem_closedBall.mpr ?_, rfl⟩
    linarith [mem_closedBall.mp hv, mem_ball.mp hp, dist_triangle v p z]
  rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

theorem chartAverage_derivative {g : Plane → ℝ}
    (hg : LocallyIntegrableOn g upperPlane volume) (p : ℍ) :
    HasFDerivAt (chartAverage g)
      (∫ w in coordWindow p 4, g w •
        (chartDifferential (planeCoordinates p) w).comp leftInsert) (planeCoordinates p) := by
  have hk := coordWindow_compact p 4
  have hu := coordWindow_upper p 4
  have h := hasFDerivAt_integrable_chart_parameter upperPlane_open upperPlane_open hk hu
    g (hg.integrableOn_compact_subset hu hk) _ chartWeight_smooth (planeCoordinates p) p.im_pos
  exact h.congr_of_eventuallyEq (chartAverage_local g p)

theorem chartAverage_smooth {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume) :
    ContDiffOn ℝ ∞ (chartAverage g) upperPlane := by
  intro x hx
  obtain ⟨p, rfl⟩ := show x ∈ range planeCoordinates by rwa [range_planeCoordinates]
  have hk := coordWindow_compact p 4
  have hu := coordWindow_upper p 4
  have h := contDiffOn_integrable_chart_parameter upperPlane_open upperPlane_open hk hu
    g (hg.integrableOn_compact_subset hu hk) _ chartWeight_smooth
  have hC := (h _ hx).contDiffAt (upperPlane_open.mem_nhds hx)
  exact (hC.congr_of_eventuallyEq (chartAverage_local g p)).contDiffWithinAt

theorem chartAverage_deriv_apply {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume)
    (p : ℍ) (v : Plane) :
    fderiv ℝ (chartAverage g) (planeCoordinates p) v =
      ∫ w in coordWindow p 4, g w *
        chartDifferential (planeCoordinates p) w (v, 0) := by
  have hu := coordWindow_upper p 4
  have hk := coordWindow_compact p 4
  have hd := chartWeight_smooth.continuousOn_fderiv_of_isOpen
    (upperPlane_open.prod upperPlane_open) (by simp)
  have hc : ContinuousOn (fun w => (chartDifferential (planeCoordinates p) w).comp leftInsert)
      (coordWindow p 4) :=
    (hd.comp ((continuous_const (y := planeCoordinates p)).prodMk continuous_id).continuousOn
      (fun w hw => ⟨p.im_pos, hu hw⟩)).clm_comp continuousOn_const
  have hi := (hg.integrableOn_compact_subset hu hk).smul_continuousOn hc hk
  rw [(chartAverage_derivative hg p).fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

theorem chartWeight_affine_tests (a b : ℝ) (p : ℍ) :
    let P := planeCoordinates p
    let Q := coordWindow p 4
    ContDiff ℝ ∞ (affineTestX a b P) ∧ ContDiff ℝ ∞ (affineTestY b P) ∧
    tsupport (affineTestX a b P) ⊆ Q ∧ tsupport (affineTestY b P) ⊆ Q := by
  have h := (chartWeight_test p).1
  have hs : tsupport (chartWeight (planeCoordinates p)) ⊆ coordWindow p 4 :=
    (chartWeight_support p).trans (image_mono (closedBall_subset_closedBall (by norm_num)))
  refine ⟨(contDiff_const.add (contDiff_const.mul contDiff_fst)).mul h,
    (contDiff_const.mul contDiff_snd).mul h, ?_, ?_⟩
  · apply Subset.trans _ hs
    apply closure_mono
    intro w hw h0
    exact hw (by rw [affineTestX, h0, mul_zero])
  · apply Subset.trans _ hs
    apply closure_mono
    intro w hw h0
    exact hw (by rw [affineTestY, h0, mul_zero])

open WP.V5.Stage1.FermiCollar

theorem weak_test_direction_integrable {f : Plane → ℂ}
    (hf : LocallyIntegrableOn f upperPlane volume) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ upperPlane)
    (v : Plane) : Integrable (fun w => f w * (fderiv ℝ φ w v : ℂ)) volume :=
  actual_test_mul_integrable upperPlane_open (fun w => fderiv ℝ φ w v)
    ((hφ.fderiv_right (by simp)).clm_apply contDiff_const) (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs) f hf

theorem chartAverage_weak_derivative {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy)
    (p : ℍ) (a b : ℝ) :
    let P := planeCoordinates p
    (fderiv ℝ (chartAverage g) P (affineField a b P) : ℂ) =
      ∫ w, gx w * (affineTestX a b P w : ℂ) + gy w * (affineTestY b P w : ℂ) := by
  let P := planeCoordinates p
  let X := affineTestX a b P
  let Y := affineTestY b P
  let f := fun w => (g w : ℂ)
  let Q := coordWindow p 4
  have hc : IsCompact Q := coordWindow_compact _ _
  have hu : Q ⊆ upperPlane := coordWindow_upper _ _
  obtain ⟨hx, hy, hX, hY⟩ := chartWeight_affine_tests a b p
  have hcx : HasCompactSupport X := hc.of_isClosed_subset (isClosed_tsupport _) hX
  have hcy : HasCompactSupport Y := hc.of_isClosed_subset (isClosed_tsupport _) hY
  have hsx : tsupport X ⊆ upperPlane := hX.trans hu
  have hsy : tsupport Y ⊆ upperPlane := hY.trans hu
  have h₁ := actual_test_mul_integrable upperPlane_open X hx hcx hsx gx h.2.1
  have h₂ := actual_test_mul_integrable upperPlane_open Y hy hcy hsy gy h.2.2.1
  have h₃ := weak_test_direction_integrable h.1 X hx hcx hsx (1, 0)
  have h₄ := weak_test_direction_integrable h.1 Y hy hcy hsy (0, 1)
  have ex := (weakGradientOn_full_formula h X hx hcx hsx).1
  have ey := (weakGradientOn_full_formula h Y hy hcy hsy).2
  have hg : LocallyIntegrableOn g upperPlane volume := Complex.reCLM.locallyIntegrableOn_comp h.1
  change (fderiv ℝ (chartAverage g) P (affineField a b P) : ℂ) =
    ∫ w, gx w * (X w : ℂ) + gy w * (Y w : ℂ)
  have he : (∫ w, gx w * (X w : ℂ) + gy w * (Y w : ℂ)) =
      ∫ w in Q, -(f w * (testX X w : ℂ) + f w * (testY Y w : ℂ)) := by
    rw [integral_add h₁ h₂, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_neg]
    · unfold f testX testY
      rw [integral_add h₃ h₄]
      unfold testX at ex
      unfold testY at ey
      rw [ex, ey]
      ring
    · intro w hw
      have h1 : w ∉ tsupport X := mt (@hX w) hw
      have h2 : w ∉ tsupport Y := mt (@hY w) hw
      simp [testX, testY, fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ h2]
  rw [he, chartAverage_deriv_apply hg p, ← integral_complex_ofReal]
  apply setIntegral_congr_fun hc.measurableSet
  intro w hw
  dsimp only [P]
  rw [chartWeight_divergence a b _ _ (show planeCoordinates p ∈ upperPlane from p.im_pos) (hu hw)]
  simp [X, Y, f, P, mul_add]

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end

/- The two affine derivatives of the average are controlled by a single
radial second moment of the original hyperbolic weak gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

theorem probability_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (u : X → ℂ) :
    ENNReal.ofReal (‖∫ x, u x ∂μ‖ ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ := by
  by_cases hu : Integrable u μ
  · by_cases hs : Integrable (fun x => ‖u x‖ ^ 2) μ
    · rw [← ofReal_integral_eq_lintegral_ofReal hs
        (Eventually.of_forall (fun x => sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      let A := ∫ x, ‖u x‖ ∂μ
      have ha : ‖∫ x, u x ∂μ‖ ≤ A := norm_integral_le_integral_norm _
      refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans ?_
      have h := integral_mono (hu.norm.const_mul (2 * A))
        (hs.add (integrable_const (A ^ 2))) (fun x => by
          change 2 * A * ‖u x‖ ≤ ‖u x‖ ^ 2 + A ^ 2
          nlinarith [sq_nonneg (‖u x‖ - A)])
      simp only [Pi.add_apply] at h
      rw [integral_const_mul, integral_add hs (integrable_const (A ^ 2)),
        integral_const, probReal_univ, one_smul] at h
      dsimp only [A] at *
      linarith
    · have ht : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂μ) = ⊤ := by
        by_contra h
        exact hs ⟨hu.norm.aestronglyMeasurable.pow 2,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)).mpr
            (lt_top_iff_ne_top.mpr h)⟩
      exact le_top.trans_eq ht.symm
  · simp [integral_undef hu]

theorem kernel_ratio (p w : ℍ) (h : kernel p w ≠ 0) :
    p.im ≤ 4 * w.im ∧ |w.re - p.re| ≤ 4 * w.im := by
  have hq : radialPhase (p : ℂ) w < 2 := by
    by_contra! hn
    apply h
    rw [kernel_eq_complexKernel, complexKernel, normalizedProfile_zero hn]
  change 1 + ((p.re - w.re) ^ 2 + (p.im - w.im) ^ 2) / (2 * p.im * w.im) < 2 at hq
  have h₂ : (p.re - w.re) ^ 2 + (p.im - w.im) ^ 2 < 1 * (2 * p.im * w.im) :=
    (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) p.im_pos) w.im_pos)).mp (by linarith)
  have hp : p.im ≤ 4 * w.im := by
    by_contra! he
    nlinarith [sq_nonneg (p.re - w.re), mul_pos p.im_pos (sub_pos.mpr he)]
  refine ⟨hp, (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_⟩
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hp w.im_pos.le, sq_nonneg (p.im - w.im)]

def fieldDerivative (a b : ℝ) (gx gy : Plane → ℂ) (w : ℍ) : ℂ :=
  gx (planeCoordinates w) * ((a + b * w.re : ℝ) : ℂ) +
    gy (planeCoordinates w) * ((b * w.im : ℝ) : ℂ)

theorem fieldDerivative_bound (a b : ℝ) (gx gy : Plane → ℂ) (w : ℍ)
    (hx : |a + b * w.re| ≤ 4 * w.im) (hy : |b * w.im| ≤ 4 * w.im) :
    ‖fieldDerivative a b gx gy w‖ ^ 2 ≤
      32 * ‖normalizedWeakGradient gx gy w‖ ^ 2 := by
  let X := ‖gx (planeCoordinates w)‖
  let Y := ‖gy (planeCoordinates w)‖
  have hi : ‖fieldDerivative a b gx gy w‖ ≤ X * (4 * w.im) + Y * (4 * w.im) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
  rw [norm_normalizedWeakGradient_sq]
  change _ ≤ 32 * (w.im ^ 2 * (X ^ 2 + Y ^ 2))
  nlinarith [sq_nonneg ((X - Y) * w.im)]

theorem radial_field_integral {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy)
    (p : ℍ) (a b : ℝ) :
    let P := planeCoordinates p
    (fderiv ℝ (chartAverage g) P (affineField a b P) : ℂ) =
      ∫ w, fieldDerivative a b gx gy w ∂radialLaw p := by
  let P := planeCoordinates p
  let X := affineTestX a b P
  let Y := affineTestY b P
  let H (w : Plane) := gx w * (X w : ℂ) + gy w * (Y w : ℂ)
  have hc := coordWindow_compact p 4
  have hu := coordWindow_upper p 4
  obtain ⟨hx, hy, hX, hY⟩ := chartWeight_affine_tests a b p
  have hcx : HasCompactSupport X := hc.of_isClosed_subset (isClosed_tsupport _) hX
  have hcy : HasCompactSupport Y := hc.of_isClosed_subset (isClosed_tsupport _) hY
  have hi : Integrable H :=
    (actual_test_mul_integrable upperPlane_open X hx hcx (hX.trans hu) gx h.2.1).add
      (actual_test_mul_integrable upperPlane_open Y hy hcy (hY.trans hu) gy h.2.2.1)
  have hs (w : Plane) (hw : w ∉ upperPlane) : H w = 0 := by
    have hx0 : w ∉ tsupport X := fun h => hw (hu (hX h))
    have hy0 : w ∉ tsupport Y := fun h => hw (hu (hY h))
    simp [H, image_eq_zero_of_notMem_tsupport hx0, image_eq_zero_of_notMem_tsupport hy0]
  dsimp only
  rw [chartAverage_weak_derivative h, radialLaw,
    integral_withDensity_eq_integral_toReal_smul (radialDensity_measurable_at p)
      (Eventually.of_forall fun w => ENNReal.ofReal_lt_top)]
  refine (integral_weighted_planeCoordinates hi.restrict.aestronglyMeasurable hs).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with w
  have hn : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_pos.ne'
  simp only [H, X, Y, affineTestX, affineTestY, P, chartWeight_actual, radialDensity,
    ENNReal.toReal_ofReal (kernel_nonneg p w), Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_div, fieldDerivative]
  simp only [planeCoordinates]
  field_simp

theorem radial_scalar_bound {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy)
    (p : ℍ) (a b : ℝ)
    (H : ∀ w, kernel p w ≠ 0 → |a + b * w.re| ≤ 4 * w.im ∧ |b * w.im| ≤ 4 * w.im) :
    let P := planeCoordinates p
    ENNReal.ofReal ((fderiv ℝ (chartAverage g) P (affineField a b P)) ^ 2) ≤
      32 * ∫⁻ w, radialDensity p w * physicalDensity gx gy w := by
  let := radialLaw_prob p
  have hm := probability_moment (radialLaw p) (fieldDerivative a b gx gy)
  rw [← radial_field_integral h, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm
  refine hm.trans ?_
  rw [radialLaw, lintegral_withDensity_eq_lintegral_mul_non_measurable volume
    (radialDensity_measurable_at p) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono
  intro w
  simp only [Pi.mul_apply]
  by_cases hw : kernel p w = 0
  · simp [radialDensity, hw]
  obtain ⟨hx, hy⟩ := H w hw
  have hle := ENNReal.ofReal_le_ofReal (fieldDerivative_bound a b gx gy w hx hy)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hle
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl hle

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end

/- Energy control on arbitrary complete quotient surfaces, for the original
measurable weak input. The comparison constant depends on the fixed averaging
kernel alone. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
namespace WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm WP.V5.Spectral.PlanarCutoffs
open WP.V5.Task2.CriticalMoving

theorem physical_chart_gradient_bound {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy) (p : ℍ) :
    let D := fderiv ℝ (chartAverage g) (planeCoordinates p)
    ENNReal.ofReal (p.im ^ 2 * ((D (1, 0)) ^ 2 + (D (0, 1)) ^ 2)) ≤
      64 * ∫⁻ w, radialDensity p w * physicalDensity gx gy w := by
  have hx := radial_scalar_bound h p p.im 0 (by
    intro w hw
    simp only [zero_mul, add_zero, abs_zero, abs_of_pos p.im_pos]
    exact ⟨(kernel_ratio _ _ hw).1, by positivity⟩)
  have hy := radial_scalar_bound h p (-p.re) 1 (by
    intro w hw
    rw [one_mul, one_mul, add_comm, ← sub_eq_add_neg, abs_of_pos w.im_pos]
    exact ⟨(kernel_ratio _ _ hw).2, by linarith [w.im_pos]⟩)
  have h1 : affineField p.im 0 (planeCoordinates p) = p.im • ((1, 0) : Plane) := by
    simp [affineField, Prod.smul_mk]
  have h2 : affineField (-p.re) 1 (planeCoordinates p) = p.im • ((0, 1) : Plane) := by
    simp [affineField, planeCoordinates, Prod.smul_mk]
  dsimp only at hx hy ⊢
  rw [h1, map_smul, smul_eq_mul, mul_pow] at hx
  rw [h2, map_smul, smul_eq_mul, mul_pow] at hy
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (add_le_add hx hy).trans_eq ?_
  rw [← add_mul, show (32 : ℝ≥0∞) + 32 = 64 by norm_num]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem realLift_at (f : OrbitSurface Γ → ℝ) (p : ℍ) :
    originalRealLift Γ f (planeCoordinates p) = f (OrbitSurface.projection Γ p) := by
  rw [originalRealLift, dite_eq_left (show 0 < (planeCoordinates p).2 from p.im_pos)]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem realLift_weak {f : OrbitSurface Γ → ℝ} {gx gy : Plane → ℂ}
    (h : IsWeakGradient Γ (fun x => (f x : ℂ)) gx gy) :
    WeakGradientOn upperPlane (fun w => (originalRealLift Γ f w : ℂ)) gx gy := by
  have he : planeLift Γ (fun q => (f q : ℂ)) = fun w => (originalRealLift Γ f w : ℂ) := by
    funext w
    unfold planeLift ActualPDE.zeroExtendedLift originalRealLift
    by_cases hw : 0 < w.2 <;> simp [hw]
  unfold IsWeakGradient at h
  rwa [he] at h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem chartAverage_quotient {f : OrbitSurface Γ → ℝ}
    (hm : Measurable f) (hf : ∀ q, f q ∈ Icc (0 : ℝ) 1)
    (hg : LocallyIntegrableOn (originalRealLift Γ f) upperPlane volume) :
    EqOn (originalRealLift Γ (radialOutput Γ f))
      (chartAverage (originalRealLift Γ f)) upperPlane := by
  intro x hx
  obtain ⟨p, rfl⟩ := show x ∈ range planeCoordinates by rwa [range_planeCoordinates]
  have he : originalRealLift Γ f ∘ planeCoordinates = f ∘ OrbitSurface.projection Γ :=
    funext (realLift_at Γ f)
  rw [realLift_at, radialOutput_lift Γ f hm hf, chartAverage_actual hg, he]

theorem radial_clamp_weak_energy (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2)
    {f : OrbitSurface Γ → ℝ} (hm : Measurable f) (hf : ∀ q, f q ∈ Icc (0 : ℝ) 1)
    {gx gy : Plane → ℂ} (h : IsWeakGradient Γ (fun x => (f x : ℂ)) gx gy) :
    weakEnergy Γ (fun q => (smoothingClamp α (radialOutput Γ f q) : ℂ)) ≤
      ENNReal.ofReal ((1 - 2 * α)⁻¹ ^ 2) * (64 * weakEnergy Γ (fun x => (f x : ℂ))) := by
  have hr := realLift_weak Γ h
  have hg : LocallyIntegrableOn (originalRealLift Γ f) upperPlane volume :=
    Complex.reCLM.locallyIntegrableOn_comp hr.1
  have he := chartAverage_quotient Γ hm hf hg
  have hu : ContDiffOn ℝ 1 (originalRealLift Γ (radialOutput Γ f)) upperPlane :=
    ((chartAverage_smooth hg).of_le (by simp)).congr he
  obtain ⟨hG, hE⟩ :=
    smoothed_original_cutoff_weak_energy Γ α hα₀ hα _ hu
  rw [weakEnergy_eq_gradientEnergy Γ hG]
  refine hE.trans (mul_le_mul' le_rfl ?_)
  rw [← radial_mass_weak_gradient Γ h, ← lintegral_const_mul' _ _ (by norm_num)]
  simp only [gradientEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply lintegral_mono
  intro p
  have hp : (p.re, p.im) ∈ upperPlane := p.im_pos
  have hd := (hu.differentiableOn one_ne_zero).differentiableAt (upperPlane_open.mem_nhds hp)
  dsimp only
  rw [hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv,
    (he.eventuallyEq_of_mem (upperPlane_open.mem_nhds hp)).fderiv_eq]
  exact physical_chart_gradient_bound hr p

/-- Same weak energy and area budgets as the quantitative cusp cutoff, at the
fixed radial scale. The comparison is uniform in the group and in the input. -/
theorem quantitative_radial_cutoff (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2)
    (c : ℝ) (hc : 0 < c) :
    ∃ (M : NNReal) (C : ℝ), 0 < C ∧
      ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
        (S : Set (OrbitSurface Δ)) (f : OrbitSurface Δ → ℝ) (v : ℝ), 1 < v →
        Measurable f → (∀ q, f q ∈ Icc (0 : ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q 3, f y = 1) →
        weakEnergy Δ (fun q => (f q : ℂ)) ≤ ENNReal.ofReal (c / Real.log v) →
        OrbitSurface.area Δ {q | f q ≠ 0} ≤ ENNReal.ofReal (c * v) →
        let φ := smoothingClamp α ∘ radialOutput Δ f
        LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Δ (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (C / Real.log v) ∧
        OrbitSurface.area Δ {q | φ q ≠ 0} ≤ ENNReal.ofReal (C * v) := by
  let CE := (1 - 2 * α)⁻¹ ^ 2 * (64 * c)
  let CA := α⁻¹ * c
  let C := max CE CA
  have hCe : CE ≤ C := le_max_left _ _
  have hCa : CA ≤ C := le_max_right _ _
  obtain ⟨M, hM⟩ := radialOutput_uniform
  refine ⟨smoothingClampLip α hα * M, C, (mul_pos (inv_pos.mpr hα₀) hc).trans_le hCa, ?_⟩
  intro Δ _ _ S f v hv hm hf hs hEn hArea
  have hL := hM Δ f hm hf
  obtain ⟨h1, h2, h3⟩ := smoothed_cutoff_plateau α hα hL S (fun q hq => by
    rw [radialOutput_plateau Δ f hm hf q (hs q hq)]
    exact sub_le_self _ hα₀.le)
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · obtain ⟨gx, gy, hg⟩ : ∃ gx gy, IsWeakGradient Δ (fun q => (f q : ℂ)) gx gy := by
      by_contra! hn
      have ht : weakEnergy Δ (fun q => (f q : ℂ)) = ⊤ := by
        simp [weakEnergy, hn]
      exact (ne_of_lt (hEn.trans_lt ENNReal.ofReal_lt_top)) ht
    have hE := radial_clamp_weak_energy Δ α hα₀ hα hm hf hg
    refine hE.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hEn)).trans ?_)
    rw [← ENNReal.ofReal_ofNat (n := 64), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hCe (Real.log_pos hv).le
  · have hA := smoothed_cutoff_support_area (OrbitSurface.area Δ) α hα₀ hα hL.continuous.measurable
    rw [radialOutput_preserves_mass Δ f hm hf] at hA
    have hfA : (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Δ) ≤
        OrbitSurface.area Δ {q | f q ≠ 0} := by
      have hSet : MeasurableSet {q : OrbitSurface Δ | f q ≠ 0} :=
        (measurableSet_singleton (0:ℝ) |>.preimage hm).compl
      calc
        _ ≤ ∫⁻ q, {q : OrbitSurface Δ | f q ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) q
            ∂OrbitSurface.area Δ := by
          apply lintegral_mono
          intro q
          by_cases hq : f q = 0
          · simp [hq]
          · simp only [indicator_of_mem (show q ∈ {q : OrbitSurface Δ | f q ≠ 0} from hq)]
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf q).2
        _ = _ := by
          rw [lintegral_indicator hSet,lintegral_const,one_mul,Measure.restrict_apply_univ]
    refine hA.trans ((mul_le_mul' le_rfl (hfA.trans hArea)).trans ?_)
    rw [← ENNReal.ofReal_inv_of_pos hα₀, ← ENNReal.ofReal_mul (inv_pos.mpr hα₀).le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCa (zero_le_one.trans hv.le))

end WP.Geometry.HyperbolicModel.CutoffSmoothing

end
