import Papers.WP.Proof.Spectral.Huang.AmbientSource.AxialFullPeriod
import Papers.WP.Proof.Spectral.Huang.AmbientSource.BilateralFermiAbel
import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualSurfacePeriodicTrace
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Displacement
import Papers.WP.Proof.Geometry.CyclicActionProper

/-! Huang (5.33) on the actual cyclic quotient of the true hyperbolic
translation, with the exact signed Fermi area and original Abel kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ShortCollarSelection
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem radialKernel_measurable_of_smooth (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Measurable (radialKernel f) := by
  let g := fun p : ℝ × ℝ => deriv f p.2 / Real.sqrt (Real.cosh p.2-Real.cosh p.1)
  let F := {p : ℝ × ℝ | p.1<p.2}.indicator g
  have hD : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hg : Measurable g := by unfold g; fun_prop
  have hF : Measurable F := hg.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hEq (ρ : ℝ) : (fun t => F (ρ,t)) = (Ioi ρ).indicator (fun t => g (ρ,t)) := by
    funext t
    by_cases ht : ρ<t <;> simp [F,ht]
  have hFun : radialKernel f = fun ρ => -(1/(Real.sqrt 2*Real.pi)) * ∫ t, F (ρ,t) := by
    funext ρ
    unfold radialKernel
    rw [hEq,integral_indicator measurableSet_Ioi]
  rw [hFun]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The printed inverse Abel kernel is Borel for a smooth real test. -/
theorem actual_radialKernel_measurable (f : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Measurable (radialKernel f) :=
  radialKernel_measurable_of_smooth f hf

variable (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

private theorem axial_radius_invariant (g : Subgroup.zpowers A) (z : ℍ) :
    (axialFermiChart A hA (g • z)).1 = (axialFermiChart A hA z).1 := by
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp g.property
  change (axialFermiChart A hA ((g : SL(2,ℝ)) • z)).1 = _
  rw [← hj,axialFermiChart_zpow]

/-- The true signed normal coordinate descends continuously to the actual
cyclic quotient. -/
def axialCyclicRadius : OrbitSurface (Subgroup.zpowers A) → ℝ :=
  OrbitSurface.descend (Subgroup.zpowers A) (fun z => (axialFermiChart A hA z).1)
    (axial_radius_invariant A hA)

theorem axialCyclicRadius_continuous : Continuous (axialCyclicRadius A hA) :=
  OrbitSurface.continuous_descend (Subgroup.zpowers A) _ (axial_radius_invariant A hA)
    (continuous_fst.comp (axialFermiChart A hA).continuous)

/-- The literal radial kernel of a positive deck repetition on the true
cyclic quotient. -/
def cyclicHyperbolicKernel (f : ℝ → ℝ) (k : ℕ) (x : OrbitSurface (Subgroup.zpowers A)) : ℝ :=
  fermiAbelProfile f ((k:ℝ)*translationLength A) (axialCyclicRadius A hA x)

private theorem axialFrame_cosh_power_displacement (k : ℕ) (p : ℝ × ℝ) :
    let L := translationLength A
    let v := (k:ℝ)*L
    let z := (axialFermiChart A hA).symm p
    Real.cosh (dist z (A^k • z)) = Real.cosh v+2*(Real.sinh (v/2))^2*(Real.sinh p.1)^2 := by
  dsimp only
  let L := translationLength A
  let v := (k:ℝ)*L
  let P := conjugator A hA
  have hZ : (axialFermiChart A hA).symm p = P • fermiPoint p.1 (L*p.2) := by
    apply (axialFermiChart A hA).injective
    rw [Homeomorph.apply_symm_apply]
    exact (axialFermiChart_frame A hA p).symm
  have hZpow := actual_frame_fermi_zpow A hA (k:ℤ) p
  simp only [zpow_natCast,Int.cast_natCast] at hZpow
  have hShift : fermiPoint p.1 (L*(p.2+(k:ℝ))) = diagonal v • fermiPoint p.1 (L*p.2) := by
    rw [show L*(p.2+(k:ℝ)) = L*p.2+v by dsimp [v]; ring,fermiPoint_shift,diagonal_smul]
  rw [hZ,hZpow,hShift,(isometry_smul ℍ P).dist_eq,fermi_diagonal_cosh_displacement]
  change 1+2*(Real.sinh (v/2))^2*(Real.cosh p.1)^2 = Real.cosh v+2*(Real.sinh (v/2))^2*(Real.sinh p.1)^2
  have he := Real.cosh_two_mul (v/2)
  rw [show 2*(v/2)=v by ring] at he
  nlinarith [Real.cosh_sq_sub_sinh_sq p.1,Real.cosh_sq_sub_sinh_sq (v/2),
    congrArg (fun x : ℝ => (2*(Real.sinh (v/2))^2)*x) (Real.cosh_sq_sub_sinh_sq p.1)]

/-- The cosh displacement of a positive power in the original signed
Fermi frame, before prescribing any radial kernel. -/
theorem actual_cyclic_frame_cosh_power_displacement (k : ℕ) (p : ℝ × ℝ) :
    let L := translationLength A
    let v := (k : ℝ) * L
    let z := (axialFermiChart A hA).symm p
    Real.cosh (dist z (A^k • z)) =
      Real.cosh v + 2 * (Real.sinh (v/2))^2 * (Real.sinh p.1)^2 :=
  axialFrame_cosh_power_displacement A hA k p

/-- The quotient kernel equals the actual displacement expression at every
lift of the same physical cyclic point. -/
theorem cyclicHyperbolicKernel_projection (f : ℝ → ℝ) (k : ℕ) (z : ℍ) :
    cyclicHyperbolicKernel A hA f k (OrbitSurface.projection (Subgroup.zpowers A) z) =
      radialKernel f (dist z (A^k • z)) := by
  let p := axialFermiChart A hA z
  have hz : (axialFermiChart A hA).symm p = z := (axialFermiChart A hA).symm_apply_apply z
  have he := axialFrame_cosh_power_displacement A hA k p
  dsimp only at he
  rw [hz] at he
  change fermiAbelProfile f ((k:ℝ)*translationLength A) p.1 = radialKernel f (dist z (A^k • z))
  unfold fermiAbelProfile
  rw [← he,Real.arcosh_cosh dist_nonneg]

private theorem axial_period_integral (L : ℝ) (hL : 0 < L) (g : ℝ → ℝ)
    (hg : Integrable (fun r => g r*Real.cosh r)) :
    IntegrableOn (fun p => g p.1) fullAxialPeriod (physicalFermiArea L) ∧
      (∫ p in fullAxialPeriod, g p.1 ∂physicalFermiArea L) = L*(∫ r, g r*Real.cosh r) := by
  let μ := (volume : Measure ℝ).restrict (Ico 0 1)
  have hμ : μ univ = 1 := by simp [μ,Real.volume_Ico]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hd : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (L*Real.cosh p.1)) := by fun_prop
  have hS : MeasurableSet fullAxialPeriod := MeasurableSet.univ.prod measurableSet_Ico
  have hG : (fun p : ℝ × ℝ => L*Real.cosh p.1*g p.1) = fun p => L*(g p.1*Real.cosh p.1) := by
    funext p
    ring
  have hI : Integrable (fun p : ℝ × ℝ => L*Real.cosh p.1*g p.1) (volume.prod μ) := by
    rw [hG]
    exact (hg.const_mul L).comp_fst μ
  refine ⟨?_,?_⟩
  · unfold IntegrableOn physicalFermiArea
    rw [restrict_withDensity hS]
    apply (integrable_withDensity_iff_integrable_smul' hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simp_rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.cosh_pos _).le),smul_eq_mul]
    unfold fullAxialPeriod
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    exact hI
  · rw [physicalFermiArea,setIntegral_withDensity_eq_setIntegral_toReal_smul hd
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _ hS]
    simp_rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.cosh_pos _).le),smul_eq_mul]
    unfold fullAxialPeriod
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ hI]
    simp_rw [integral_const,Measure.real_def]
    simp only [hμ,ENNReal.toReal_one,one_smul]
    calc
      _ = ∫ r : ℝ, L*(g r*Real.cosh r) := by
        apply integral_congr_ae
        exact ae_of_all _ fun r => by
          change L*Real.cosh r*g r = L*(g r*Real.cosh r)
          ring
      _ = _ := integral_const_mul L (fun r : ℝ => g r*Real.cosh r)

/-- Formula (5.33) for the actual cyclic orbital integral of one oriented
repetition. The power is evaluated on the whole true quotient and the period
is the original translation length, regardless of sign of its SL trace. -/
theorem actual_hyperbolic_orbital_row (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f)
    (k : ℕ) (hk : 0 < k) :
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    Integrable (cyclicHyperbolicKernel A hA f k) (OrbitSurface.area (Subgroup.zpowers A)) ∧
      (∫ x, cyclicHyperbolicKernel A hA f k x ∂OrbitSurface.area (Subgroup.zpowers A)) =
      translationLength A/(2*Real.sinh (((k:ℝ)*translationLength A)/2)) *
        f ((k:ℝ)*translationLength A) := by
  dsimp only
  let : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  let : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  let L := translationLength A
  let v := (k:ℝ)*L
  let g := fermiAbelProfile f v
  have hL : 0 < L := translationLength_pos A hA
  have hv : 0 < v := mul_pos (by exact_mod_cast hk) hL
  have hB := bilateral_fermi_abel f hSmooth hSupport v hv
  have hM : Measurable (cyclicHyperbolicKernel A hA f k) :=
    (radialKernel_measurable_of_smooth f hSmooth).comp (by
      have hc := axialCyclicRadius_continuous A hA
      have hArc : Measurable Real.arcosh := by unfold Real.arcosh; fun_prop
      exact hArc.comp (by fun_prop))
  have hMP := axialFullPeriod_measurePreserving A hA
  have he : (fun p => cyclicHyperbolicKernel A hA f k (axialCyclicProjection A hA p)) =
      fun p => g p.1 := by
    funext p
    change g ((axialFermiChart A hA ((axialFermiChart A hA).symm p)).1) = g p.1
    rw [Homeomorph.apply_symm_apply]
  have hPeriod := axial_period_integral L hL g hB.1
  refine ⟨?_,?_⟩
  · rw [← hMP.map_eq,integrable_map_measure hM.aestronglyMeasurable hMP.measurable.aemeasurable]
    change IntegrableOn (fun p => cyclicHyperbolicKernel A hA f k (axialCyclicProjection A hA p))
      fullAxialPeriod (physicalFermiArea L)
    rw [he]
    exact hPeriod.1
  · rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable hM.aestronglyMeasurable,
      he,hPeriod.2,hB.2]
    change L*(f v/(2*Real.sinh (v/2))) = L/(2*Real.sinh (v/2))*f v
    ring

end WP.V5.AmbientSpectral
