import Papers.WP.Proof.Geometry.ActualWeakInwardReflection.RadialPhysicalEnergyReflection
import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.PeriodicWeakRepresentatives

/-! Even reflection of the actual period-one weak `H¹` cylinder across
its central boundary. The two traces match by reflecting one common
approximating sequence. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem cylinderDX_radialReflection (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    cylinderDX (v ∘ radialReflection) = -(cylinderDX v ∘ radialReflection) := by
  funext p
  have h := fderiv_comp p (hv.differentiable (by norm_num) (radialReflection p))
    (radialReflection_contDiff.differentiable (by norm_num) p)
  simp only [cylinderDX, h, ContinuousLinearMap.comp_apply, radialReflection_fderiv,
    Pi.neg_apply, Function.comp_apply]
  rw [show ((-1, 0) : Plane) = -(1, 0) from by simp]
  exact map_neg _ _

private theorem cylinderDY_radialReflection (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) :
    cylinderDY (v ∘ radialReflection) = cylinderDY v ∘ radialReflection := by
  funext p
  have h := fderiv_comp p (hv.differentiable (by norm_num) (radialReflection p))
    (radialReflection_contDiff.differentiable (by norm_num) p)
  simp only [cylinderDY, h, ContinuousLinearMap.comp_apply, radialReflection_fderiv,
    Function.comp_apply, neg_zero]

private theorem cylinderNorm_radialReflection {lo hi : ℝ} {v : Plane → ℂ}
    (hv : AEStronglyMeasurable v (cylinderMeasure lo hi)) :
    eLpNorm (v ∘ radialReflection) 2 (cylinderMeasure (-hi) (-lo)) =
      eLpNorm v 2 (cylinderMeasure lo hi) := by
  have hm : MeasurePreserving radialReflection (cylinderMeasure (-hi) (-lo))
      (cylinderMeasure lo hi) := by
    change MeasurePreserving radialReflection (modeCellMeasure (-hi) (-lo)) (modeCellMeasure lo hi)
    simpa only [neg_neg] using radialReflection_cell_measure (-hi) (-lo)
  exact eLpNorm_comp_measurePreserving hv hm

private theorem cylinderReflection_L2 {lo hi : ℝ} {v : Plane → ℂ}
    (hv : MemLp v 2 (cylinderMeasure lo hi)) :
    MemLp (v ∘ radialReflection) 2 (cylinderMeasure (-hi) (-lo)) :=
  radialReflection_memLp lo hi v hv

/-- Reflection exchanges the two original traces and changes only the sign
of the radial weak derivative. -/
theorem radialReflection_hasCylinderH1Traces {lo hi : ℝ} {f gx gy : Plane → ℂ}
    {qL qR : ℝ → ℂ} (h : hasCylinderH1Traces lo hi f gx gy qL qR) :
    hasCylinderH1Traces (-hi) (-lo) (f ∘ radialReflection) (-(gx ∘ radialReflection))
      (gy ∘ radialReflection) qR qL := by
  obtain ⟨hw, hp, hxp, hyp, hf, hx, hy, hqL, hqR, seq, hseq, hconv, hL, hR⟩ := h
  refine ⟨radialReflection_weakGradient lo hi f gx gy hw,
    radialReflection_periodic f hp, fun r θ => congrArg Neg.neg (hxp (-r) θ),
    radialReflection_periodic gy hyp,
    cylinderReflection_L2 hf, (cylinderReflection_L2 hx).neg, cylinderReflection_L2 hy,
    hqR, hqL, (fun n => seq n ∘ radialReflection), ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hseq n).1.comp radialReflection_contDiff, radialReflection_periodic _ (hseq n).2⟩
  · have hdist (n : ℕ) :
        cylinderH1Distance (-hi) (-lo) (seq n ∘ radialReflection)
          (cylinderDX (seq n ∘ radialReflection)) (cylinderDY (seq n ∘ radialReflection))
          (f ∘ radialReflection) (-(gx ∘ radialReflection)) (gy ∘ radialReflection) =
        cylinderH1Distance lo hi (seq n) (cylinderDX (seq n)) (cylinderDY (seq n)) f gx gy := by
      have hn := (hseq n).1
      have mx : Continuous (cylinderDX (seq n)) :=
        (hn.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have my : Continuous (cylinderDY (seq n)) :=
        (hn.continuous_fderiv (by norm_num)).clm_apply continuous_const
      rw [cylinderDX_radialReflection _ hn, cylinderDY_radialReflection _ hn]
      unfold cylinderH1Distance
      rw [show -(cylinderDX (seq n) ∘ radialReflection) - -(gx ∘ radialReflection) =
          -((cylinderDX (seq n) - gx) ∘ radialReflection) from by
        funext p
        change -cylinderDX (seq n) (radialReflection p) - -gx (radialReflection p) =
          -(cylinderDX (seq n) (radialReflection p) - gx (radialReflection p))
        abel]
      rw [eLpNorm_neg]
      change eLpNorm ((seq n - f) ∘ radialReflection) 2 (cylinderMeasure (-hi) (-lo)) +
        eLpNorm ((cylinderDX (seq n) - gx) ∘ radialReflection) 2 (cylinderMeasure (-hi) (-lo)) +
        eLpNorm ((cylinderDY (seq n) - gy) ∘ radialReflection) 2 (cylinderMeasure (-hi) (-lo)) = _
      rw [cylinderNorm_radialReflection
          (hn.continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable),
        cylinderNorm_radialReflection (mx.aestronglyMeasurable.sub hx.aestronglyMeasurable),
        cylinderNorm_radialReflection (my.aestronglyMeasurable.sub hy.aestronglyMeasurable)]
    simpa only [cylinderH1Converges, hdist] using hconv
  · simpa only [cylinderTraceConverges, Function.comp_apply, radialReflection, neg_neg] using hR
  · simpa only [cylinderTraceConverges, Function.comp_apply, radialReflection, neg_neg] using hL

/-- The literal even extension on the full double cylinder has a weak
gradient across the central geodesic. The input derivative representatives
may be arbitrary. L²-periodic representatives are obtained internally. -/
theorem periodOne_weakH1_evenReflection (R : ℝ) (hR : 0 < R)
    (f gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder 0 R) f gx gy)
    (hp : cylinderPeriodic f) (hf : MemLp f 2 (cylinderMeasure 0 R))
    (hx : MemLp gx 2 (cylinderMeasure 0 R)) (hy : MemLp gy 2 (cylinderMeasure 0 R)) :
    let gX := cylinderWeakPeriodization gx
    let gY := cylinderWeakPeriodization gy
    let u := cylinderGlue 0 (f ∘ radialReflection) f
    let uX := cylinderGlue 0 (-(gX ∘ radialReflection)) gX
    let uY := cylinderGlue 0 (gY ∘ radialReflection) gY
    WeakGradientOn (openCylinder (-R) R) u uX uY ∧
    cylinderPeriodic u ∧ MemLp u 2 (cylinderMeasure (-R) R) ∧
    MemLp uX 2 (cylinderMeasure (-R) R) ∧ MemLp uY 2 (cylinderMeasure (-R) R) ∧
    (∀ p, 0 < p.1 → u p = f p) ∧
    gX =ᵐ[volume.restrict (openCylinder 0 R)] gx ∧
    gY =ᵐ[volume.restrict (openCylinder 0 R)] gy := by
  obtain ⟨hwP, hpX, hpY, haX, haY, hX, hY⟩ :=
    periodic_weak_H1_representatives 0 R f gx gy hw hp hx hy
  obtain ⟨qL, qR, htr⟩ :=
    ApprovedClassical.cylinder_h1_density 0 R hR f (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) hwP hp hpX hpY hf hX hY
  have hr := radialReflection_hasCylinderH1Traces htr
  rw [neg_zero] at hr
  have hg := ApprovedClassical.cylinder_h1_completion_gluing.2 (-R) 0 R
    (neg_lt_zero.mpr hR) hR _ _ _ _ _ _ _ _ _ _ hr htr (EventuallyEq.refl _ _)
  obtain ⟨_, _, _, _, hfR, hxR, hyR, _⟩ := hr
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, haX, haY⟩
  · intro r θ
    unfold cylinderGlue
    split_ifs
    · exact hp (-r) θ
    · exact hp r θ
  · exact cylinderGlue_memLp (-R) 0 R (neg_nonpos.mpr hR.le) hR.le
      _ _ hfR hf
  · exact cylinderGlue_memLp (-R) 0 R (neg_nonpos.mpr hR.le) hR.le
      _ _ hxR hX
  · exact cylinderGlue_memLp (-R) 0 R (neg_nonpos.mpr hR.le) hR.le
      _ _ hyR hY
  · intro p h
    exact ite_eq_right (not_le.mpr h)

/-- The even extension doubles the physical energy. The right-hand side
uses the given representatives, before any periodic representative choice. -/
theorem periodOne_evenReflection_physicalEnergy (ell R : ℝ) (hR : 0 < R)
    (f gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder 0 R) f gx gy)
    (hp : cylinderPeriodic f)
    (hOrig : Integrable (cylinderWeakPhysicalDensity ell gx gy) (cylinderMeasure 0 R)) :
    let gX := cylinderWeakPeriodization gx
    let gY := cylinderWeakPeriodization gy
    let uX := cylinderGlue 0 (-(gX ∘ radialReflection)) gX
    let uY := cylinderGlue 0 (gY ∘ radialReflection) gY
    Integrable (cylinderWeakPhysicalDensity ell uX uY) (cylinderMeasure (-R) R) ∧
      (∫ p, cylinderWeakPhysicalDensity ell uX uY p ∂cylinderMeasure (-R) R) =
        2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂cylinderMeasure 0 R := by
  obtain ⟨haX, haY⟩ := periodic_weak_gradient_periodization_ae 0 R f gx gy hw hp
  let gX := cylinderWeakPeriodization gx
  let gY := cylinderWeakPeriodization gy
  let vX := -(gX ∘ radialReflection)
  let vY := gY ∘ radialReflection
  let uX := cylinderGlue 0 vX gX
  let uY := cylinderGlue 0 vY gY
  let D := cylinderWeakPhysicalDensity ell uX uY
  have hD : D =ᵐ[modeCellMeasure 0 R] cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [cylinderGlue_ae_right 0 R vX gX, cylinderGlue_ae_right 0 R vY gY,
      cylinder_strip_ae_on_cell haX, cylinder_strip_ae_on_cell haY] with p hL hM hA hB
    simp only [D, uX, uY, cylinderWeakPhysicalDensity, hL, hM, gX, gY, hA, hB]
  have hDr : D =ᵐ[modeCellMeasure (-R) 0] cylinderWeakPhysicalDensity ell vX vY := by
    filter_upwards [cylinderGlue_ae_left (-R) 0 vX gX, cylinderGlue_ae_left (-R) 0 vY gY]
      with p hA hB
    simp only [D, uX, uY, cylinderWeakPhysicalDensity, hA, hB]
  have hDg : cylinderWeakPhysicalDensity ell gX gY =ᵐ[modeCellMeasure 0 R]
      cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [cylinder_strip_ae_on_cell haX, cylinder_strip_ae_on_cell haY] with p hA hB
    simp only [cylinderWeakPhysicalDensity, gX, gY, hA, hB]
  have hPeriod : Integrable (cylinderWeakPhysicalDensity ell gX gY) (modeCellMeasure 0 R) :=
    hOrig.congr hDg.symm
  obtain ⟨hReflected, he⟩ :=
    radialReflection_physical_energy_integral ell 0 R gX gY hPeriod
  rw [neg_zero] at hReflected he
  change (∫ p, cylinderWeakPhysicalDensity ell vX vY p ∂modeCellMeasure (-R) 0) = _ at he
  have hRight : Integrable D (modeCellMeasure 0 R) := hOrig.congr hD.symm
  have hLeft := hReflected.congr hDr.symm
  change Integrable D (modeCellMeasure (-R) R) ∧
    (∫ p, D p ∂modeCellMeasure (-R) R) =
      2 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure 0 R
  rw [modeCellMeasure_split (-R) 0 R (neg_nonpos.mpr hR.le) hR.le]
  refine ⟨hLeft.add_measure hRight, ?_⟩
  rw [integral_add_measure hLeft hRight, integral_congr_ae hDr, integral_congr_ae hD, he,
    integral_congr_ae hDg, two_mul]

end WP.V5.Stage1.FermiCollar
