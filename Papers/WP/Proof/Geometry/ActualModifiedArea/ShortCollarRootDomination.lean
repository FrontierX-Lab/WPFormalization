import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.Area
import Papers.WP.Proof.Geometry.ActualModifiedArea.RootDomination

/-! The only unbounded change from old to new root area is on very
short physical collars. Keeping these collars as an exact error measure
will allow comparison of the new and old WP limits in the other direction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Spectral.ModifiedArea

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Spectral.CuspAngularNorm WP.V5.Local.ConformalWitness.CuspDiskFamily

variable {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n)

local instance shortRootLiftDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance shortRootLiftFree : IsCancelSMul C.lift.group ℍ := C.free
local instance shortRootFilledMeasurable : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance shortRootFilledBorel : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

private abbrev Length := Classes.length C.lift.group

private noncomputable def collarFamilyAddition (s : Finset (Classes.Primitive C.lift.group)) :
    Measure (OrbitSurface C.lift.group) :=
  actualFiniteAddedMeasure s C.lift.group collarB (classDeck C.lift.group)
    (classDeck_hyperbolic C.lift.group)
    (fun c => Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2)))

/-- The genuine added measure only from the originally selected collars
with physical waist at most the new threshold. -/
def shortWaistAddedMeasure (t : ℝ) : Measure (OrbitSurface C.lift.group) :=
  collarFamilyAddition C ((sourceShortClasses C).filter (fun c => Length C c ≤ t))

private theorem relativeFactor_le_at_length_gt (t : ℝ) (ht : 0 < t)
    (c : Classes.Primitive C.lift.group) (hc : t < Length C c)
    (q : OrbitSurface C.lift.group) :
    relativeFactor C c q ≤ (max 1 (5*collarB/t))^2 := by
  have hOne : (1 : ℝ) ≤ max 1 (5*collarB/t) := le_max_left _ _
  by_cases hq : q ∈ classBufferedRegion C.lift.group c
  · rw [relativeFactor, dite_eq_left hq]
    let f := oldFermiDensity (translationLength (classDeck C.lift.group c)) (periodCoordinate C c q hq).1
    have hf : t < f := by
      change t < Classes.length C.lift.group c at hc
      rw [← classDeck_length] at hc
      exact hc.trans_le (le_mul_of_one_le_right (ht.trans hc).le (Real.one_le_cosh _))
    have hfp : 0 < f := ht.trans hf
    have hBound := (inflated_density_bounds collarB f collarB_positive).2.2
    have hDiv : inflatedDensity collarB f / f ≤ max 1 (5*collarB/t) := by
      apply (div_le_iff₀ hfp).mpr
      apply hBound.trans
      apply max_le
      · have h := (div_le_iff₀ ht).mp (le_max_right (1 : ℝ) (5*collarB/t))
        exact h.trans (mul_le_mul_of_nonneg_left hf.le (zero_le_one.trans hOne))
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hfp.le
    have hNonneg : 0 ≤ inflatedDensity collarB f / f := div_nonneg
      (hfp.le.trans (inflated_density_bounds collarB f collarB_positive).2.1) hfp.le
    exact (sq_le_sq₀ hNonneg (zero_le_one.trans hOne)).mpr hDiv
  · rw [relativeFactor_eq_one_outside C c q hq]
    nlinarith

private theorem collarFamilyAddition_eq_density
    (s : Finset (Classes.Primitive C.lift.group)) (hs : s ⊆ sourceShortClasses C) :
    collarFamilyAddition C s = (OrbitSurface.area C.lift.group).withDensity
      (fun q => ∑ c ∈ s, ENNReal.ofReal (relativeFactor C c q - 1)) := by
  have hsum : collarFamilyAddition C s = ∑ c ∈ s,
      (OrbitSurface.area C.lift.group).withDensity (fun q => ENNReal.ofReal (relativeFactor C c q-1)) := by
    unfold collarFamilyAddition actualFiniteAddedMeasure
    apply Finset.sum_congr rfl
    intro c hc
    exact original_class_added_measure_eq_density C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp (hs hc))
  rw [hsum]
  ext S hS
  rw [Measure.finsetSum_apply, withDensity_apply _ hS,lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c _
    exact withDensity_apply _ hS
  · intro c hc
    exact ((relativeFactor_continuous C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp (hs hc))).sub
      continuous_const).measurable.ennreal_ofReal

private theorem large_collar_area_le (t : ℝ) (ht : 0 < t) :
    collarFamilyAddition C ((sourceShortClasses C).filter (fun c => ¬ Length C c ≤ t)) ≤
      ENNReal.ofReal ((max 1 (5*collarB/t))^2) • OrbitSurface.area C.lift.group := by
  let S := (sourceShortClasses C).filter (fun c => ¬ Length C c ≤ t)
  let K := (max 1 (5*collarB/t))^2
  change collarFamilyAddition C S ≤ _
  rw [collarFamilyAddition_eq_density C S (Finset.filter_subset _ _),← withDensity_const]
  apply withDensity_mono
  filter_upwards with q
  change (∑ c ∈ S, ENNReal.ofReal (relativeFactor C c q - 1)) ≤ ENNReal.ofReal K
  by_cases h : ∃ c ∈ S, q ∈ classBufferedRegion C.lift.group c
  · obtain ⟨c,hc,hq⟩ := h
    rw [Finset.sum_eq_single c]
    · apply ENNReal.ofReal_le_ofReal
      exact (sub_le_self _ zero_le_one).trans
        (relativeFactor_le_at_length_gt C t ht c
          (lt_of_not_ge (Finset.mem_filter.mp hc).2) q)
    · intro d hd hdc
      have hdis := all_short_buffers_pairwise_disjoint C.lift.group (source_actual_area_finite C)
        c d (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1 hdc.symm
      have hn : q ∉ classBufferedRegion C.lift.group d := fun he => Set.disjoint_left.mp hdis hq he
      rw [relativeFactor_eq_one_outside C d q hn,sub_self,ENNReal.ofReal_zero]
    · exact fun hh => False.elim (hh hc)
  · rw [Finset.sum_eq_zero]
    · exact bot_le
    · intro c hc
      rw [relativeFactor_eq_one_outside C c q (fun hq => h ⟨c,hc,hq⟩),
        sub_self,ENNReal.ofReal_zero]

/-- The area modification equals a controlled old-area part plus the
exact addition from the genuinely very short collars. -/
theorem new_filled_measure_le_old_plus_short_waists (t : ℝ) (ht : 0 < t) :
    filledModifiedMeasure C ≤
      ENNReal.ofReal (1 + (max 1 (5*collarB/t))^2) • oldFilledMeasure C +
        Measure.map (oldPoint C.lift.group) (shortWaistAddedMeasure C t) := by
  let μ := OrbitSurface.area C.lift.group
  let K := (max 1 (5*collarB/t))^2
  let S := shortWaistAddedMeasure C t
  let L := collarFamilyAddition C ((sourceShortClasses C).filter (fun c => ¬ Length C c ≤ t))
  have hSplit : selectedAddedMeasure C = S + L := by
    unfold selectedAddedMeasure S shortWaistAddedMeasure L collarFamilyAddition actualFiniteAddedMeasure
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hOld : regularizedMeasure C normInnerCut normInnerCut_pos ≤ μ :=
    regularizedMeasure_le_original C _ _ (normInnerCut_le_outer.trans (by norm_num))
  have hLarge : L ≤ ENNReal.ofReal K • μ := large_collar_area_le C t ht
  have h : modifiedOldMeasure C ≤ ENNReal.ofReal (1+K) • μ + S := by
    rw [modifiedOldMeasure,hSplit]
    calc
      _ ≤ μ + (S + ENNReal.ofReal K • μ) := add_le_add hOld (add_le_add le_rfl hLarge)
      _ = ENNReal.ofReal (1+K) • μ + S := by
        rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,add_smul,one_smul,
          add_comm S, add_assoc]
  have hm := (continuous_oldPoint C.lift.group).measurable
  have hMap := Measure.map_mono h hm
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable] at hMap
  exact hMap

theorem shortWaistAddedMeasure_mass_le (t : ℝ) :
    shortWaistAddedMeasure C t univ ≤
      ENNReal.ofReal ((100*collarB^2) * ∑ c ∈ (sourceShortClasses C).filter (fun c => Length C c ≤ t),
        (Length C c)⁻¹) := by
  have h := actual_finite_added_area
    ((sourceShortClasses C).filter (fun c => Length C c ≤ t)) C.lift.group collarB collarB_positive
    (classDeck C.lift.group) (classDeck_hyperbolic C.lift.group)
    (fun c => Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2)))
  simpa only [shortWaistAddedMeasure,collarFamilyAddition,classDeck_length,Length] using h

end WP.V5.Spectral.ModifiedArea
