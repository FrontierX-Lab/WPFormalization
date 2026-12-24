import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualInjectivePieceL2

/-! A genuine half-open Fermi cell is injective in the actual cyclic quotient.
The true hyperbolic area and L2 mass descend by the existing quotient measure,
not by a chosen product measure or an assumed measurable representative. -/

noncomputable section

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

def axialFermiPeriodCell (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (lo hi : ℝ) : Set ℍ :=
  (axialFermiChart A hA).symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)

theorem measurableSet_axialFermiPeriodCell (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (lo hi : ℝ) :
    MeasurableSet (axialFermiPeriodCell A hA lo hi) :=
  (axialFermiChart A hA).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioo.prod measurableSet_Ico)

theorem axialFermiPeriodCell_projection_injective (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (lo hi : ℝ) :
    InjOn (OrbitSurface.projection (Subgroup.zpowers A)) (axialFermiPeriodCell A hA lo hi) := by
  intro z hz w hw heq
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨gamma, heq⟩ := (OrbitSurface.projection_eq_iff (Subgroup.zpowers A) _ _).mp heq
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp gamma.property
  have hc := congrArg (axialFermiChart A hA) heq
  change axialFermiChart A hA ((gamma : SL(2, ℝ)) • (axialFermiChart A hA).symm p) = _ at hc
  rw [← hn, axialFermiChart_zpow, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply] at hc
  have htheta := congrArg Prod.snd hc
  dsimp only at htheta
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [hp.2.2, hq.2.1]
  have hhi : (n : ℝ) < 1 := by linarith [hp.2.1, hq.2.2]
  have hln : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hhn : n < 1 := by exact_mod_cast hhi
  have hn0 : n = 0 := by omega
  change (gamma : SL(2, ℝ)) • (axialFermiChart A hA).symm p =
    (axialFermiChart A hA).symm q at heq
  rw [← hn, hn0, zpow_zero, one_smul] at heq
  exact heq

theorem axialFermiChart_symm_measurePreserving (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) :
    MeasurePreserving (axialFermiChart A hA).symm
      (physicalFermiArea (translationLength A)) volume := by
  have hm := (measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator A hA))
    volume).comp (physicalFermiHomeomorph_measurePreserving (translationLength A)
      (translationLength_pos A hA))
  convert hm using 1
  funext p
  apply (axialFermiChart A hA).injective
  rw [Homeomorph.apply_symm_apply]
  exact (axialFermiChart_frame A hA p).symm

theorem physical_cell_measure_le (ell hi : ℝ) (hell : 0 < ell) (hhi : 0 ≤ hi) :
    (physicalFermiArea ell).restrict (cylinderCell 0 hi) ≤
      ENNReal.ofReal (ell * Real.cosh hi) • modeCellMeasure 0 hi := by
  unfold physicalFermiArea cylinderCell
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Icc)]
  change (modeCellMeasure 0 hi).withDensity (fun p => ENNReal.ofReal (ell * Real.cosh p.1)) ≤ _
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hell.le
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg hp.1.1.le, abs_of_nonneg hhi]
  exact hp.1.2.le

theorem physical_half_cell_memLp (ell hi : ℝ) (hell : 0 < ell) (hhi : 0 ≤ hi)
    (v : Plane → ℂ) (hv : MemLp v 2 (modeCellMeasure 0 hi)) :
    MemLp v 2 ((physicalFermiArea ell).restrict (Ioo 0 hi ×ˢ Ico (0 : ℝ) 1)) := by
  have hm := hv.of_measure_le_smul ENNReal.ofReal_ne_top (physical_cell_measure_le ell hi hell hhi)
  exact hm.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Subset.refl _) Ico_subset_Icc_self) le_rfl)

theorem periodicCyclicFunction_memLp_periodCell (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]
    (hi : ℝ) (hhi : 0 ≤ hi) (v : Plane → ℂ) (hp : cylinderPeriodic v)
    (hv : MemLp v 2 (modeCellMeasure 0 hi)) :
    MemLp (periodicCyclicFunction A hA v hp) 2
      ((OrbitSurface.area (Subgroup.zpowers A)).restrict
        (OrbitSurface.projection (Subgroup.zpowers A) '' axialFermiPeriodCell A hA 0 hi)) := by
  let e := (axialFermiChart A hA).symm
  let S := Ioo (0 : ℝ) hi ×ˢ Ico (0 : ℝ) 1
  let U := periodicCyclicFunction A hA v hp
  have hm := axialFermiChart_symm_measurePreserving A hA
  have hmap := e.measurableEmbedding.restrict_map (physicalFermiArea (translationLength A)) (e '' S)
  rw [hm.map_eq, Set.preimage_image_eq S e.injective] at hmap
  have hlift : MemLp (U ∘ OrbitSurface.projection (Subgroup.zpowers A)) 2
      (volume.restrict (axialFermiPeriodCell A hA 0 hi)) := by
    rw [show axialFermiPeriodCell A hA 0 hi = e '' S from rfl, hmap]
    apply e.measurableEmbedding.memLp_map_measure_iff.mpr
    have hphysical := physical_half_cell_memLp (translationLength A) hi
      (translationLength_pos A hA) hhi v hv
    simpa only [Function.comp_def, U, e, periodicCyclicFunction_projection,
      Homeomorph.apply_symm_apply, S] using hphysical
  exact actual_quotient_piece_memLp (Subgroup.zpowers A)
    (measurableSet_axialFermiPeriodCell A hA 0 hi)
    (axialFermiPeriodCell_projection_injective A hA 0 hi) U hlift

end WP.V5.Stage1.FermiCollar
