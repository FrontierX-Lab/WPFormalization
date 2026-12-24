import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceStatistic
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes

/-! The genuine smooth modified area is a measurable WP statistic. Its
cusp correction is deterministic and its collar correction is an exact
weighted sum over the original short class catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups BigOperators ENNReal

universe u v w z

namespace WP.V5.Spectral.ModifiedArea
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspPhysicalArea
open WP.V5.AnnularMean WP.V5.Stage1.SphereMean WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private def collarAddedRadius (ell : ℝ) : ℝ := Real.arsinh (1 / Real.sinh (ell / 2))

/-- The actual added area of one full selected collar, as a function of its
physical waist length. The angular period is one in the native measure. -/
def collarAddedMass (ell : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo (-collarAddedRadius ell) (collarAddedRadius ell),
    ENNReal.ofReal (addedFermiArea collarB ell r)

theorem collarAddedMass_measurable : Measurable collarAddedMass := by
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo (-collarAddedRadius p.1) (collarAddedRadius p.1)}
  have hR : Measurable collarAddedRadius := by
    unfold collarAddedRadius
    exact Real.continuous_arsinh.measurable.comp (by fun_prop)
  have hS : MeasurableSet S :=
    (measurableSet_lt (hR.comp measurable_fst).neg measurable_snd).inter
      (measurableSet_lt measurable_snd (hR.comp measurable_fst))
  have hD : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (addedFermiArea collarB p.1 p.2)) := by
    unfold addedFermiArea inflatedFermiDensity inflatedDensity oldFermiDensity
    have hp : Measurable (fun p : ℝ × ℝ =>
        CollarInflation.profile (p.1 * Real.cosh p.2 / collarB)) :=
      profile_smooth.continuous.measurable.comp (by fun_prop)
    fun_prop
  have hm := (hD.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert hm using 1
  funext ell
  unfold collarAddedMass
  exact (lintegral_indicator measurableSet_Ioo _).symm

def oldCuspTailMass (e : ℝ) : ℝ≥0∞ :=
  ((parameterArea (uniformHeight e)).restrict (parameterStrip e (uniformHeight e))) univ

private theorem original_cusp_tail_mass_constant {Gamma : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Gamma n) (j : Fin C.atlas.count)
    (e : ℝ) (he : 0 < e) (hes : e ≤ 1/4) :
    let := C.discrete
    let := C.free
    (OrbitSurface.area C.lift.group).restrict (cuspRegion C.lift.group e (C.atlas.generator j)) univ =
      oldCuspTailMass e := by
  dsimp only
  let := C.discrete
  let := C.free
  have h := (physical_cusp_measurePreserving C j e he hes (uniformHeight e)).measure_preimage
    (s := univ) MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,oldCuspTailMass] using h.symm

private theorem new_cusp_disk_mass_constant {Gamma : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Gamma n) (j : Fin C.atlas.count) (e : ℝ) :
    cuspMeasure C j e univ = cuspParameterMeasure e univ := by
  rw [cuspMeasure,Measure.map_apply (projectedPhysical_measurable C j _) MeasurableSet.univ,
    preimage_univ]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {g n : ℕ} (hs : WP.Stable g n)
  (X : G.Moduli g n (fun _ => 0))

/-- Exact contribution of the replaced cusps on the actual filled surface,
using the original cusp labels and the same Gauss–Bonnet mass. -/
private theorem source_replaced_cusp_mass :
    let C := (W.typeData g n hs).sourceCusps X
    regularizedMeasure C normInnerCut normInnerCut_pos univ =
      (ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) -
        (n : ℝ≥0∞) * oldCuspTailMass normInnerCut) +
      (n : ℝ≥0∞) * cuspParameterMeasure normInnerCut univ := by
  let C := (W.typeData g n hs).sourceCusps X
  let e := normInnerCut
  let he := normInnerCut_pos
  let := C.discrete
  let := C.free
  let μ := OrbitSurface.area C.lift.group
  let K := uniformCore C e he
  have hes : e ≤ 1/4 := normInnerCut_le_outer.trans (by norm_num)
  have hcusp : C.atlas.count = n := by
    have h := Fintype.card_congr C.labels
    simpa only [Fintype.card_fin] using h.symm
  have htail : μ.restrict Kᶜ univ = (n : ℝ≥0∞) * oldCuspTailMass e := by
    dsimp only [μ,K]
    rw [←source_cusp_sum_measure C e he hes,Measure.finsetSum_apply]
    simp only [original_cusp_tail_mass_constant C _ e he hes,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hcusp]
  have htailFin : μ.restrict Kᶜ univ ≠ ⊤ := by
    exact ne_top_of_le_ne_top (source_actual_area_finite C) (Measure.restrict_le_self univ)
  have hcore : μ.restrict K univ = μ univ - (n : ℝ≥0∞) * oldCuspTailMass e := by
    simp only [Measure.restrict_apply_univ] at htail htailFin ⊢
    rw [←htail,←measure_add_measure_compl (uniform_core_closed C e he).measurableSet]
    exact (ENNReal.add_sub_cancel_right htailFin).symm
  change regularizedMeasure C e he univ = _
  rw [regularizedMeasure,Measure.add_apply,Measure.finsetSum_apply]
  change μ.restrict K univ + (∑ j : Fin C.atlas.count, cuspMeasure C j e univ) = _
  rw [hcore,source_lift_total_area W hs X]
  simp only [new_cusp_disk_mass_constant C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hcusp]
  rfl

/-- The actual area differs from a deterministic cusp correction by the
original weighted sum of all independently selected short collars. -/
theorem wpModifiedArea_eq_short_sum :
    wpModifiedArea W hs X =
      (ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) -
        (n : ℝ≥0∞) * oldCuspTailMass normInnerCut) +
      (n : ℝ≥0∞) * cuspParameterMeasure normInnerCut univ +
      actualSimpleSum (A.model g n X) collarDelta collarAddedMass := by
  let C := (W.typeData g n hs).sourceCusps X
  let := C.discrete
  let := C.free
  have hAdd : selectedAddedMeasure C univ =
      ∑ c ∈ sourceShortClasses C, collarAddedMass (Classes.length C.lift.group c) := by
    rw [selectedAddedMeasure,actualFiniteAddedMeasure,Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [actualHyperbolicAddedMeasure,actual_added_mass_eq_radial,classDeck_length]
    rfl
  rw [wpModifiedArea_eq,filled_modified_mass,modifiedOldMeasure,Measure.add_apply]
  change regularizedMeasure C normInnerCut normInnerCut_pos univ + selectedAddedMeasure C univ = _
  rw [source_replaced_cusp_mass W hs X,hAdd]
  rw [sourceShortClasses_weighted_sum W hs X]

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W)

include MI Slices in
/-- The actual random filled area is Borel on the original WP moduli,
including the exact small-length selection threshold. -/
theorem wpModifiedArea_sphere_measurable {n : ℕ} (hs : WP.Stable 0 n) :
    Measurable (fun X : G.Moduli 0 n (fun _ => 0) => wpModifiedArea W hs X) := by
  simp_rw [wpModifiedArea_eq_short_sum]
  exact measurable_const.add ((actual_simple_nn_scalar_law T MI A hc W Slices hs
    collarDelta collarAddedMass collarAddedMass_measurable).1)

include MI Slices in
/-- Expected actual modified area in (N.4) on the same normalized WP
sphere law, with integrability proved before forming the expectation. -/
theorem wpModifiedArea_sphere_mean_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 3 ≤ n) (hs : WP.Stable 0 n),
      Integrable (fun X => (wpModifiedArea W hs X).toReal) (wpProbability G 0 n) ∧
      (∫ X, (wpModifiedArea W hs X).toReal ∂wpProbability G 0 n) ≤ C * n := by
  obtain ⟨D,hD,hmean⟩ := actual_sphere_inverse_waist_bound T MI A hc W Slices 1 (by norm_num)
  let B : ℝ := 100 * collarB ^ 2
  refine ⟨2 * Real.pi + B * (D * collarDelta),by
    have := Real.pi_pos
    have := collarDelta_positive
    dsimp [B]; positivity,?_⟩
  intro n hn hs
  let : IsProbabilityMeasure (wpProbability G 0 n) :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  let Z (X : G.Moduli 0 n (fun _ => 0)) :=
    actualSimpleSum (A.model 0 n X) collarDelta (fun L => L⁻¹)
  have hZ (X : G.Moduli 0 n (fun _ => 0)) : 0 ≤ Z X := by
    apply Finset.sum_nonneg
    intro c _
    exact inv_nonneg.mpr ((A.model 0 n X).curves.representative c).period_pos.le
  have hMean := hmean n hn collarDelta collarDelta_positive.le
    (collarDelta_lt_half.le.trans (by norm_num))
  have hI : Integrable Z (wpProbability G 0 n) := hMean.1
  have hdom : Integrable (fun X => 2 * Real.pi * (n : ℝ) + B * Z X) (wpProbability G 0 n) :=
    (integrable_const _).add (hI.const_mul B)
  have hbound (X : G.Moduli 0 n (fun _ => 0)) :
      (wpModifiedArea W hs X).toReal ≤ 2 * Real.pi * (n : ℝ) + B * Z X := by
    have h := wp_modified_area_upper W hs X
    simp only [Nat.cast_zero,mul_zero,zero_sub] at h
    have hgn : 0 ≤ 2 * Real.pi * (-2 + (n : ℝ)) := by
      have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_nonneg (by positivity) (by linarith)
    have hBZ : 0 ≤ (100 * collarB ^ 2) * Z X := mul_nonneg (by positivity) (hZ X)
    rw [←ENNReal.ofReal_add hgn hBZ] at h
    have ht := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
      ENNReal.ofReal_ne_top).mpr h
    rw [ENNReal.toReal_ofReal (add_nonneg hgn hBZ)] at ht
    have hbase : 2 * Real.pi * (-2 + (n : ℝ)) ≤ 2 * Real.pi * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact ht.trans (add_le_add hbase le_rfl)
  have hA : Integrable (fun X => (wpModifiedArea W hs X).toReal) (wpProbability G 0 n) := by
    apply hdom.mono' (wpModifiedArea_sphere_measurable W T MI Slices hs).ennreal_toReal.aestronglyMeasurable
    apply Eventually.of_forall
    intro X
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact hbound X
  refine ⟨hA,(integral_mono hA hdom hbound).trans ?_⟩
  rw [integral_add (integrable_const _) (hI.const_mul B),integral_const,integral_const_mul,
    probReal_univ,one_smul]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : (∫ X, Z X ∂wpProbability G 0 n) ≤ D * collarDelta * n := hMean.2
  calc
    _ ≤ 2 * Real.pi * (n : ℝ) + B * (D * collarDelta * n) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hB)
    _ = _ := by ring

/-- Real and nonnegative integration represent the same mean modified
area on the actual original moduli law. -/
theorem wpModifiedArea_sphere_lintegral_eq {n : ℕ} (hs : WP.Stable 0 n)
    (hI : Integrable (fun X => (wpModifiedArea W hs X).toReal) (wpProbability G 0 n)) :
    (∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n) =
      ENNReal.ofReal (∫ X, (wpModifiedArea W hs X).toReal ∂wpProbability G 0 n) := by
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall
    (fun _ => ENNReal.toReal_nonneg))]
  apply lintegral_congr
  intro X
  rw [ENNReal.ofReal_toReal]
  rw [wpModifiedArea_eq]
  exact modified_area_finite ((W.typeData 0 n hs).sourceCusps X)

include MI Slices in
/-- Nonnegative form of the original expected-area bound (N.4). -/
theorem wpModifiedArea_sphere_lintegral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n → ∀ hs : WP.Stable 0 n,
      (∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n) ≤ ENNReal.ofReal (C*n) := by
  obtain ⟨C,hC,hB⟩ := wpModifiedArea_sphere_mean_bound W T MI Slices
  refine ⟨C,hC,?_⟩
  intro n hn hs
  obtain ⟨hI,hM⟩ := hB n hn hs
  rw [wpModifiedArea_sphere_lintegral_eq W hs hI]
  exact ENNReal.ofReal_le_ofReal hM

end WP.V5.Spectral.ModifiedArea
