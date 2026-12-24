import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.OldCuspTail
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Bound

/-! The pointwise old/new area comparison on the original regularized
surface outside the exceptionally deep cusp tails in (N.5). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspDisk

private theorem cusp_density_lower {b u : ℝ} (hb : 0 < b) (hb' : b ≤ 2*Real.pi) (hu : 0 ≤ u) :
    b * Real.exp (-2*Real.pi*u) ≤ WP.V5.Spectral.CuspDisk.density b u := by
  have hp : 0 < 1+b*u := by positivity
  have hLog : Real.log (1+b*u) ≤ 2*Real.pi*u := by
    have h := Real.log_le_sub_one_of_pos hp
    have h' := mul_le_mul_of_nonneg_right hb' hu
    linarith only [h,h']
  have ht : transition u ≤ 1 := Real.smoothTransition.le_one _
  have h := mul_le_mul_of_nonneg_left hLog (sub_nonneg.mpr ht)
  have hLower : Real.log b - (2*Real.pi*u) ≤ logDensity b u := by
    unfold logDensity
    nlinarith only [h]
  have hExp := Real.exp_monotone hLower
  rw [Real.exp_sub,Real.exp_log hb,div_eq_mul_inv,← Real.exp_neg] at hExp
  unfold WP.V5.Spectral.CuspDisk.density
  simpa only [neg_mul] using hExp

/-- The deterministic factor in the old/new measure comparison.
It is fixed by the original truncation and the physical depth. -/
def rootDensityCoefficient (b τ : ℝ) : ℝ :=
  Real.exp (4*Real.pi*(uniformHeight (cuspCutAtDepth b τ)-uniformHeight b))

private theorem rootDensityCoefficient_one_le (b τ : ℝ) (hb : 0 < b) (hτ : 0 ≤ τ) :
    1 ≤ rootDensityCoefficient b τ := by
  unfold rootDensityCoefficient
  rw [uniformHeight_cuspCutAtDepth,← Real.exp_zero]
  have hE := Real.one_le_exp_iff.mpr hτ
  have hY := uniform_height_pos b hb
  apply Real.exp_monotone
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr ((mul_one (uniformHeight b)).symm.le.trans
    (mul_le_mul_of_nonneg_left hE hY.le))

private theorem rootDensityComparison_at_parameter
    (b τ u : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4) (hu : 0 ≤ u)
    (hU : uniformHeight b + u ≤ uniformHeight (cuspCutAtDepth b τ)) :
    1/(uniformHeight b + u)^2 ≤ rootDensityCoefficient b τ * (WP.V5.Spectral.CuspDisk.density (2*Real.sinh b) u)^2 := by
  let Y := uniformHeight b
  let T := uniformHeight (cuspCutAtDepth b τ) - Y
  let c := 2*Real.sinh b
  have hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hb)
  have hY : 0 < Y := uniform_height_pos b hb
  have hUT : u ≤ T := by dsimp only [T,Y]; linarith only [hU]
  have hB : 1/(Y+u) ≤ c := by
    have h := one_div_le_one_div_of_le hY (le_add_of_nonneg_right hu)
    have hy : 1/Y = c := by unfold Y uniformHeight c; rw [one_div_one_div]
    rwa [hy] at h
  have hLow := cusp_density_lower hc (source_cusp_circumference_small b hb') hu
  have hE := Real.exp_monotone
    (show -2*Real.pi*T ≤ -2*Real.pi*u by nlinarith only [hUT,Real.pi_pos])
  have hC : c * Real.exp (-2*Real.pi*T) ≤ WP.V5.Spectral.CuspDisk.density c u :=
    (mul_le_mul_of_nonneg_left hE hc.le).trans hLow
  have hSq := (sq_le_sq₀ (by positivity : 0 ≤ c * Real.exp (-2*Real.pi*T))
    (density_positive c u).le).mpr hC
  have hAtom : rootDensityCoefficient b τ * (c*Real.exp (-2*Real.pi*T))^2 = c^2 := by
    change Real.exp (4*Real.pi*T) * (c*Real.exp (-2*Real.pi*T))^2 = c^2
    rw [mul_pow,← Real.exp_nat_mul]
    change Real.exp (4*Real.pi*T) * (c^2 * Real.exp ((2:ℝ)*(-2*Real.pi*T))) = c^2
    rw [show (2:ℝ)*(-2*Real.pi*T) = -(4*Real.pi*T) by ring,mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hSq' := mul_le_mul_of_nonneg_left hSq
    (show 0 ≤ rootDensityCoefficient b τ from (Real.exp_pos _).le)
  rw [hAtom] at hSq'
  have hSqB : (1/(Y+u))^2 ≤ c^2 :=
    (sq_le_sq₀ (by positivity) hc.le).mpr hB
  simpa only [div_pow,one_pow] using hSqB.trans hSq'

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

private theorem original_cusp_measure_outside_deep_le_modified
    (b τ : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (j : Fin C.atlas.count) :
    ((OrbitSurface.area C.lift.group).restrict (cuspRegion C.lift.group b (C.atlas.generator j))).restrict
      (oldDeepCuspTails C b hb τ)ᶜ ≤
        ENNReal.ofReal (rootDensityCoefficient b τ) • cuspMeasure C j b := by
  let Y := uniformHeight b
  let e := cuspCutAtDepth b τ
  let he := cuspCutAtDepth_pos hb τ
  let K := (oldDeepCuspTails C b hb τ)ᶜ
  let q := projectedPhysical C j Y
  let S := parameterStrip b Y
  let w₀ (p : ℝ×ℝ) := ENNReal.ofReal (1/(Y+p.2)^2)
  let w₁ (p : ℝ×ℝ) := ENNReal.ofReal ((WP.V5.Spectral.CuspDisk.density (2*Real.sinh b) p.2)^2)
  let d := ENNReal.ofReal (rootDensityCoefficient b τ)
  have hq : Measurable q := projectedPhysical_measurable C j Y
  have hK : MeasurableSet K := (old_deep_cusp_tails_open C b hb τ).measurableSet.compl
  have hSK : ∀ p ∈ q ⁻¹' K ∩ S, w₀ p ≤ d*w₁ p := by
    intro p hp
    have hp0 : 0 ≤ p.2 := by
      have h : uniformHeight b < uniformHeight b + p.2 := hp.2.2
      linarith only [h]
    have hp1 : Y + p.2 ≤ uniformHeight e := by
      by_contra! h
      have hS' : p ∈ parameterStrip e Y := ⟨hp.2.1,h⟩
      have hn : q p ∈ q '' parameterStrip e Y := ⟨p,hS',rfl⟩
      rw [show q = projectedPhysical C j Y from rfl,projected_strip_image C j e he Y,
        ← uniform_tail_range C j e he] at hn
      exact hp.1 (mem_iUnion.mpr ⟨j,hn⟩)
    dsimp only [w₀,d,w₁]
    rw [← ENNReal.ofReal_mul
      (show 0 ≤ rootDensityCoefficient b τ from (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (rootDensityComparison_at_parameter b τ p.2 hb hb' hp0 hp1)
  have hParam : (((volume : Measure (ℝ×ℝ)).withDensity w₀).restrict S).restrict (q ⁻¹' K) ≤
      d • ((volume.withDensity w₁).restrict S) := by
    apply Measure.le_iff.mpr
    intro A hA
    have hDiff := hA.inter (hK.preimage hq)
    have hS : MeasurableSet S := parameterStrip_measurable b Y
    rw [Measure.restrict_apply hA,Measure.restrict_apply hDiff,withDensity_apply _ (hDiff.inter hS),
      Measure.smul_apply,Measure.restrict_apply hA,withDensity_apply _ (hA.inter hS)]
    change (∫⁻ p in (A ∩ q ⁻¹' K) ∩ S, w₀ p) ≤ d * ∫⁻ p in A ∩ S,w₁ p
    rw [← lintegral_const_mul' d w₁ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ p in (A ∩ q ⁻¹' K) ∩ S,d*w₁ p := by
        apply setLIntegral_mono' (hDiff.inter hS)
        intro p hp
        exact hSK p ⟨hp.1.2,hp.2⟩
      _ ≤ _ := by
        have hs : (A ∩ q ⁻¹' K) ∩ S ⊆ A ∩ S := fun _ hp => ⟨hp.1.1,hp.2⟩
        exact lintegral_mono' (Measure.restrict_mono_set volume hs) le_rfl
  change ((OrbitSurface.area C.lift.group).restrict _).restrict K ≤ d • cuspMeasure C j b
  rw [← (physical_cusp_measurePreserving C j b hb hb' Y).map_eq, Measure.restrict_map hq hK]
  have hMap := Measure.map_mono hParam hq
  rw [Measure.map_smul _ hq.aemeasurable] at hMap
  exact hMap

/-- The original-area measure restricted outside the actual deep cusps is
dominated by the actual cusp-regularized area, on the same quotient.
Adding the positive collar contribution can only increase the right side. -/
theorem original_measure_outside_deep_cusps_le_regularized
    (b τ : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4) (hτ : 0 ≤ τ) :
    (OrbitSurface.area C.lift.group).restrict (oldDeepCuspTails C b hb τ)ᶜ ≤
      ENNReal.ofReal (rootDensityCoefficient b τ) • regularizedMeasure C b hb := by
  let μ := OrbitSurface.area C.lift.group
  let d := ENNReal.ofReal (rootDensityCoefficient b τ)
  let K := (oldDeepCuspTails C b hb τ)ᶜ
  let E := uniformCore C b hb
  have hK : MeasurableSet K := (old_deep_cusp_tails_open C b hb τ).measurableSet.compl
  have hE : MeasurableSet E := (uniform_core_closed C b hb).measurableSet
  have hD : 1 ≤ d := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (rootDensityCoefficient_one_le b τ hb hτ)
  change μ.restrict K ≤ d • regularizedMeasure C b hb
  apply Measure.le_iff.mpr
  intro A hA
  have hE' : μ.restrict E (A ∩ K) ≤ d * μ.restrict E A := calc
    _ ≤ μ.restrict E A := measure_mono inter_subset_left
    _ = 1 * μ.restrict E A := (one_mul _).symm
    _ ≤ _ := by gcongr
  have hSide (j : Fin C.atlas.count) :
      μ.restrict (cuspRegion C.lift.group b (C.atlas.generator j)) (A ∩ K) ≤ d * cuspMeasure C j b A := by
    have h := original_cusp_measure_outside_deep_le_modified C b τ hb hb' j A
    rw [Measure.restrict_apply hA, Measure.smul_apply] at h
    exact h
  rw [Measure.restrict_apply hA,Measure.smul_apply,regularizedMeasure,Measure.add_apply,
    Measure.finsetSum_apply]
  change μ (A ∩ K) ≤ d * (μ.restrict E A + ∑ j, cuspMeasure C j b A)
  rw [mul_add,Finset.mul_sum]
  have hOld : μ (A ∩ K) = μ.restrict E (A ∩ K) +
      ∑ j : Fin C.atlas.count,
        μ.restrict (cuspRegion C.lift.group b (C.atlas.generator j)) (A ∩ K) := by
    have hd := congrArg (fun σ : Measure (OrbitSurface C.lift.group) => σ (A∩K))
      (Measure.restrict_add_restrict_compl (μ := μ) hE)
    change (μ.restrict E + μ.restrict Eᶜ) (A ∩ K) = μ (A ∩ K) at hd
    rw [Measure.add_apply,← source_cusp_sum_measure C b hb hb',Measure.finsetSum_apply] at hd
    exact hd.symm
  rw [hOld]
  exact add_le_add hE' (Finset.sum_le_sum (fun j _ => hSide j))

/-- The pointwise bounded-test estimate for (N.5) on the original
surface. The right-hand measure can include the actual positive collar
inflation, since it dominates the cusp-regularized measure. -/
theorem original_area_root_test_le_modified_with_deep_tail
    (b τ : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4) (hτ : 0 ≤ τ) (hn : 3 ≤ n)
    (hArea : OrbitSurface.area C.lift.group univ =
      ENNReal.ofReal (2*Real.pi*((n : ℝ)-2)))
    (ν : Measure (OrbitSurface C.lift.group)) (hν : regularizedMeasure C b hb ≤ ν)
    (F : OrbitSurface C.lift.group → ℝ≥0∞) (hF : ∀ p, F p ≤ 1) :
    let μ := OrbitSurface.area C.lift.group
    (μ univ)⁻¹ * (∫⁻ p, F p ∂μ) ≤
      ((μ univ)⁻¹ * ENNReal.ofReal (rootDensityCoefficient b τ)) *
        (∫⁻ p, F p ∂ν) +
        ENNReal.ofReal ((3 * (2*Real.sinh b)/(2*Real.pi))*Real.exp (-τ)) := by
  dsimp only
  let μ := OrbitSurface.area C.lift.group
  let D := oldDeepCuspTails C b hb τ
  let d := ENNReal.ofReal (rootDensityCoefficient b τ)
  have hD : MeasurableSet D := (old_deep_cusp_tails_open C b hb τ).measurableSet
  have hν' : d • regularizedMeasure C b hb ≤ d • ν := by
    apply Measure.le_iff.mpr
    intro S _
    rw [Measure.smul_apply,Measure.smul_apply]
    change d * regularizedMeasure C b hb S ≤ d * ν S
    gcongr
  have hRest : μ.restrict Dᶜ ≤ d • ν :=
    (original_measure_outside_deep_cusps_le_regularized C b τ hb hb' hτ).trans hν'
  have hI₁ : (∫⁻ p, F p ∂μ.restrict Dᶜ) ≤ d * ∫⁻ p, F p ∂ν := by
    have h := lintegral_mono' hRest (le_refl F)
    rw [lintegral_smul_measure] at h
    exact h
  have hI₂ : (∫⁻ p, F p ∂μ.restrict D) ≤ μ D := by
    have h := lintegral_mono (μ := μ.restrict D) (show F ≤ fun _ => 1 from hF)
    rwa [lintegral_const,one_mul,Measure.restrict_apply_univ] at h
  have hI : (∫⁻ p, F p ∂μ) ≤ d * (∫⁻ p, F p ∂ν) + μ D := calc
    _ = (∫⁻ p, F p ∂μ.restrict Dᶜ) + ∫⁻ p, F p ∂μ.restrict D := by
      rw [← lintegral_add_measure,add_comm (μ.restrict Dᶜ),Measure.restrict_add_restrict_compl hD]
    _ ≤ _ := add_le_add hI₁ hI₂
  have hScale : (μ univ)⁻¹ * (∫⁻ p, F p ∂μ) ≤
    (μ univ)⁻¹ * (d * (∫⁻ p, F p ∂ν) + μ D) := by gcongr
  rw [mul_add,← mul_assoc] at hScale
  exact hScale.trans (add_le_add le_rfl (old_area_root_deep_cusp_tail_le C b hb hb' τ hτ hn hArea))

end WP.V5.Local.ConformalWitness.DenseEndpoint
