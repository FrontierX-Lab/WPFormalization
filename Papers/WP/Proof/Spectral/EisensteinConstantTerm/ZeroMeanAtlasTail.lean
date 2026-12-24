import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspTailEnergy

/-! For an arbitrary original width-one atlas, the actual compact core
and finite bands leave only tails with a vanishing angular Poincaré bound. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspFourier WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

/-- The union of actual cusp tails above a common physical height. -/
def originalAtlasDeepTails (Y : ℝ) : Set (ActualPDE.Surface Γ) :=
  ⋃ j : Fin C.count,
    OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 Y)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem original_physical_band_in_atlas_cusp (j : Fin C.count) (a H : ℝ)
    (ha : C.height j < a) :
    physicalCuspAnnulus Γ (C.scaling j) a H ⊆
      range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) := by
  rintro x ⟨_,⟨z,hz,rfl⟩,rfl⟩
  change z.re ∈ Ico (0:ℝ) 1 ∧ z.im ∈ Icc a H at hz
  refine ⟨⟨(z.re,z.im),⟨hz.1,ha.trans_le hz.2.1⟩⟩,?_⟩
  change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩) = _
  rw [upperPoint_coordinates]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A compact enlargement of the original core contains the complement of
the actual tails at any common height above the original atlas thresholds. -/
theorem exists_compact_original_atlas_trim (Y : ℝ) :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧ Kᶜ ⊆ originalAtlasDeepTails Γ C Y := by
  let B (j : Fin C.count) :=
    cuspBandMap Γ C j '' (Icc (0:ℝ) 1 ×ˢ Icc (C.height j) Y)
  let K := C.core ∪ ⋃ j,B j
  have hB (j : Fin C.count) : IsCompact (B j) :=
    (isCompact_Icc.prod isCompact_Icc).image (cuspBandMap_continuous Γ C j)
  refine ⟨K,C.compact_core.union (isCompact_iUnion hB),?_⟩
  intro q hq
  have hq' : q ∈ univ \ C.core := ⟨mem_univ _,fun h => hq (Or.inl h)⟩
  rw [C.exterior] at hq'
  obtain ⟨j,p,rfl⟩ := mem_iUnion.mp hq'
  have hpY : Y<p.val.2 := by
    by_contra! h
    apply hq
    right
    apply mem_iUnion.mpr
    refine ⟨j,⟨p.val,⟨Ico_subset_Icc_self p.property.1,⟨p.property.2.le,h⟩⟩,?_⟩⟩
    simp only [cuspBandMap,Cusps.tailMap,max_eq_right p.property.2.le]
  let z := Cusps.upperPoint p.val.1 ⟨p.val.2,(C.height_pos j).trans p.property.2⟩
  have hz : z ∈ horoballStrip 1 Y := by
    change z.re ∈ Ico (0:ℝ) 1 ∧ Y < z.im
    simpa [z,Cusps.upperPoint,UpperHalfPlane.re,UpperHalfPlane.im] using And.intro p.property.1 hpY
  exact mem_iUnion.mpr ⟨j,⟨C.scaling j • z,⟨z,hz,rfl⟩,rfl⟩⟩

/-- For the original arbitrary cusp atlas, one copy of the ambient weak
energy controls the mass of all deep zero-mean tails simultaneously. -/
theorem original_atlas_zero_mean_tail_mass_le
    (b : ℝ) (hb : 0 < b) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (hHeight : ∀ j, C.height j < b⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hE : weakEnergy Γ f < ⊤) (hzero : WP.V5.Stage1.DenseCuspZero.HasZeroTailMeans C b f) :
    WP.V5.Stage1.DenseCuspZero.squareMass f (originalAtlasDeepTails Γ C b⁻¹) ≤
      ENNReal.ofReal (b^2/(4*Real.pi^2))*weakEnergy Γ f := by
  obtain ⟨gx,gy,hg⟩ := WP.V5.Stage1.DenseCuspZero.exists_gradient_of_weakEnergy_lt_top hE
  let P := OrbitSurface.projection Γ
  let S (j : Fin C.count) (m : ℕ) := framedPhysicalBand (C.scaling j) b⁻¹ (b⁻¹+m)
  let A (j : Fin C.count) (m : ℕ) := P '' S j m
  let U (m : ℕ) := ⋃ j, A j m
  let c := ENNReal.ofReal (b^2/(4*Real.pi^2))
  let D (z : ℍ) := ENNReal.ofReal (z.im^2 * (‖gx (z.re,z.im)‖^2+‖gy (z.re,z.im)‖^2))
  have hS (j : Fin C.count) (m : ℕ) : MeasurableSet (S j m) :=
    (Homeomorph.smul (C.scaling j) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_physicalPeriodBand _ _)
  have hInj (j : Fin C.count) (m : ℕ) : InjOn P (S j m) := by
    have hBand : S j m ⊆ cuspPeriodStrip (C.scaling j) 1 (1/4) :=
      physicalPeriodBand_subset_quarter _ _ _ hdeep
    have hp := atlas_generator_primitive Γ C j
    exact (projection_injOn_cuspPeriodStrip Γ (C.generator j) hp.1 hp.2.1 hp.2.2 (C.scaling j) 1 (1/4) (by norm_num) (by norm_num) le_rfl (atlas_generator_signed_frame Γ C j)).mono hBand
  have hA (j : Fin C.count) (m : ℕ) : MeasurableSet (A j m) :=
    (hS j m).image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn (hInj j m)
  have hDisj (m : ℕ) : Pairwise fun i j => Disjoint (A i m) (A j m) :=
    fun i j hij => (C.disjoint i j hij).mono
      (original_physical_band_in_atlas_cusp Γ C i _ _ (hHeight i))
      (original_physical_band_in_atlas_cusp Γ C j _ _ (hHeight j))
  have hDisjS (m : ℕ) : Pairwise fun i j => Disjoint (S i m) (S j m) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact Set.disjoint_left.mp (hDisj m hij) ⟨z,hz,rfl⟩ ⟨z,hw,rfl⟩
  have hInjUnion (m : ℕ) : InjOn P (⋃ j,S j m) := by
    intro z hz w hw hEq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    by_cases h : i=j
    · subst j
      exact hInj i m hi hj hEq
    · exact (Set.disjoint_left.mp (hDisj m h) ⟨z,hi,rfl⟩ ⟨w,hj,hEq.symm⟩).elim
  have hEnergy (m : ℕ) :
      (∑ j, actualWeakPieceEnergy (S j m) gx gy) ≤ weakEnergy Γ f := by
    rw [weakEnergy_eq_gradientEnergy Γ hg]
    have hSum : (∫⁻ z in ⋃ j,S j m,D z) = ∑ j,∫⁻ z in S j m,D z := by
      rw [lintegral_iUnion (fun j => hS j m) (hDisjS m),tsum_fintype]
    change (∑ j,∫⁻ z in S j m,D z) ≤ _
    rw [←hSum]
    exact actual_injective_lintegral_le_fundamentalDomain Γ _ (MeasurableSet.iUnion fun j => hS j m)
      (hInjUnion m) _ (actual_whole_weak_density_aemeasurable Γ f gx gy hg)
      (actual_whole_weak_density_deck_invariant Γ f gx gy hg)
  have hBound (m : ℕ) : WP.V5.Stage1.DenseCuspZero.squareMass f (U m) ≤ c*weakEnergy Γ f := by
    unfold WP.V5.Stage1.DenseCuspZero.squareMass U
    rw [lintegral_iUnion (fun j => hA j m) (hDisj m),tsum_fintype]
    calc
      _ ≤ ∑ j,c*actualWeakPieceEnergy (S j m) gx gy :=
        Finset.sum_le_sum fun j _ => actual_zero_mean_cusp_band_mass_le Γ C j b (b⁻¹+m) hb hdeep
          hG hf hg hE ((hzero j).mono fun _ h => h.2)
      _ ≤ _ := by rw [←Finset.mul_sum]; gcongr; exact hEnergy m
  have hMono : Monotone U := by
    intro m n hmn
    apply iUnion_mono
    intro j
    apply image_mono
    apply image_mono
    intro z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.trans (by gcongr)⟩
  have hCover : originalAtlasDeepTails Γ C b⁻¹ ⊆ ⋃ m,U m := by
    intro q hq
    obtain ⟨j,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hq
    obtain ⟨m,hm⟩ := exists_nat_ge (z.im-b⁻¹)
    apply mem_iUnion.mpr
    refine ⟨m,mem_iUnion.mpr ⟨j,⟨C.scaling j • z,⟨z,?_,rfl⟩,rfl⟩⟩⟩
    exact ⟨hz.1,hz.2.le,by linarith⟩
  apply (lintegral_mono' (Measure.restrict_mono hCover le_rfl) le_rfl).trans
  change WP.V5.Stage1.DenseCuspZero.squareMass f (⋃ m,U m) ≤ _
  unfold WP.V5.Stage1.DenseCuspZero.squareMass
  rw [setLIntegral_iUnion_of_directed _ hMono.directed_le]
  exact iSup_le hBound

#print axioms exists_compact_original_atlas_trim
#print axioms original_atlas_zero_mean_tail_mass_le

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
