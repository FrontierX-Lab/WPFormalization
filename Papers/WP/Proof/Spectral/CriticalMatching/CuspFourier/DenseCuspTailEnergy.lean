import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspZeroCutoff
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ActualWeakCuspBand
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget

/-! Exhausting the original normalized cusp tails by disjoint physical bands.
The ambient weak energy is charged once across all original cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CuspFourier WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.UniformCusps
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

local notation "Γ" => C.lift.group

/-- A common upper endpoint exhausts all tails. Pairwise disjointness on the
actual quotient lets the band contributions draw on one ambient energy. -/
theorem original_tail_mass_le_of_bands (b : ℝ) (hb : 0 < b)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    {f : ActualPDE.Surface Γ → ℂ} {gx gy : Plane → ℂ} (hg : IsWeakGradient Γ f gx gy)
    {K : ℝ≥0∞}
    (hband : ∀ (j : Fin C.atlas.count) (m : ℕ),
      squareMass f (physicalCuspAnnulus Γ (C.atlas.scaling j) b⁻¹ (b⁻¹ + m)) ≤
        K * actualWeakPieceEnergy (framedPhysicalBand (C.atlas.scaling j) b⁻¹ (b⁻¹ + m)) gx gy) :
    squareMass f (parabolicThinPart Γ (circumferenceDepth b)) ≤ K * weakEnergy Γ f := by
  let P := OrbitSurface.projection Γ
  let S (j : Fin C.atlas.count) (m : ℕ) := framedPhysicalBand (C.atlas.scaling j) b⁻¹ (b⁻¹ + m)
  let A (j : Fin C.atlas.count) (m : ℕ) := P '' S j m
  let U (m : ℕ) := ⋃ j, A j m
  let T := parabolicThinPart Γ (circumferenceDepth b)
  have hquarter : ∀ j m, S j m ⊆ cuspPeriodStrip (C.atlas.scaling j) 1 (1 / 4) :=
    fun j m => physicalPeriodBand_subset_quarter _ _ _ hdeep
  have hS (j : Fin C.atlas.count) (m : ℕ) : MeasurableSet (S j m) :=
    (Homeomorph.smul (C.atlas.scaling j) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_physicalPeriodBand _ _)
  have hinj (j : Fin C.atlas.count) (m : ℕ) : InjOn P (S j m) :=
    (projection_injOn_cuspPeriodStrip Γ (C.atlas.generator j) (generator_primitive C j).1
      (generator_abs_trace C j) (generator_primitive C j).2 (C.atlas.scaling j) 1 (1 / 4)
      (by norm_num) (by norm_num) le_rfl (generator_signed_frame C j)).mono (hquarter j m)
  have hA (j : Fin C.atlas.count) (m : ℕ) : MeasurableSet (A j m) :=
    (hS j m).image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn (hinj j m)
  have hASub (j : Fin C.atlas.count) (m : ℕ) :
      A j m ⊆ range (uniformTail C j (1 / 4) (by norm_num)) := by
    rw [uniform_tail_range]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hquarter j m hz
    apply (displacementRegion_inFrame (C.atlas.scaling j) (C.atlas.generator j) (1 / 4) p).mpr
    exact (signed_mem_horoball_iff _ 1 (1 / 4) (generator_signed_frame C j) (by norm_num) p).mp hp.2
  have hdA (m : ℕ) : Pairwise fun i j => Disjoint (A i m) (A j m) :=
    fun i j hij => (uniform_tails_disjoint C (1 / 4) (by norm_num) le_rfl i j hij).mono
      (hASub i m) (hASub j m)
  have hdS (m : ℕ) : Pairwise fun i j => Disjoint (S i m) (S j m) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (hdA m hij) ⟨z, hzi, rfl⟩ ⟨z, hzj, rfl⟩
  have hinjUnion (m : ℕ) : InjOn P (⋃ j, S j m) := by
    intro z hz p hp heq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    by_cases hij : i = j
    · subst j
      exact hinj i m hi hj heq
    · exact (Set.disjoint_left.mp (hdA m hij) ⟨z, hi, rfl⟩ ⟨p, hj, heq.symm⟩).elim
  have hE (m : ℕ) : (∑ j, actualWeakPieceEnergy (S j m) gx gy) ≤ weakEnergy Γ f := by
    rw [weakEnergy_eq_gradientEnergy Γ hg]
    unfold actualWeakPieceEnergy
    have heq : (∫⁻ z in ⋃ j, S j m, ENNReal.ofReal (z.im ^ 2 *
        (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))) =
        ∑ j, ∫⁻ z in S j m, ENNReal.ofReal (z.im ^ 2 *
          (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)) := by
      rw [lintegral_iUnion (fun j => hS j m) (hdS m), tsum_fintype]
    rw [← heq]
    exact actual_injective_lintegral_le_fundamentalDomain Γ _ (MeasurableSet.iUnion fun j => hS j m)
      (hinjUnion m) _ (actual_whole_weak_density_aemeasurable Γ f gx gy hg)
      (actual_whole_weak_density_deck_invariant Γ f gx gy hg)
  have hUB (m : ℕ) : squareMass f (U m) ≤ K * weakEnergy Γ f := by
    unfold U squareMass
    rw [lintegral_iUnion (fun j => hA j m) (hdA m), tsum_fintype]
    calc
      _ ≤ ∑ j, K * actualWeakPieceEnergy (S j m) gx gy := Finset.sum_le_sum (fun j _ => hband j m)
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hE m
  have hmono : Monotone U := by
    intro m k hmk
    apply iUnion_mono
    intro j
    apply image_mono
    apply image_mono
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans (by gcongr)⟩
  have hTU : T ⊆ ⋃ m, U m := by
    intro x hx
    have hcu := source_core_eq_canonical C (circumferenceDepth b) (depth_pos hb)
    have hcomp : x ∉ uniformCore C (circumferenceDepth b) (depth_pos hb) := by
      rw [hcu]
      exact fun hxK => hxK hx
    have hIn : x ∈ ⋃ j, range (uniformTail C j (circumferenceDepth b) (depth_pos hb)) :=
      not_not.mp hcomp
    obtain ⟨j, q, rfl⟩ := mem_iUnion.mp hIn
    have hlow : b⁻¹ < q.val.2 := by
      rw [← uniformHeight_circumferenceDepth b]
      exact q.property.2
    obtain ⟨m, hm⟩ := exists_nat_ge (q.val.2 - b⁻¹)
    apply mem_iUnion.mpr
    refine ⟨m, mem_iUnion.mpr ⟨j, ?_⟩⟩
    let z := Cusps.upperPoint q.val.1 ⟨q.val.2, (by positivity : 0 < b⁻¹).trans hlow⟩
    refine ⟨C.atlas.scaling j • z, ⟨z, ?_, rfl⟩, rfl⟩
    have hzre : z.re = q.val.1 := by simp [z, Cusps.upperPoint, UpperHalfPlane.re]
    have hzim : z.im = q.val.2 := by simp [z, Cusps.upperPoint, UpperHalfPlane.im]
    unfold physicalPeriodBand
    rw [mem_ofPred_eq, hzre, hzim]
    exact ⟨q.property.1, hlow.le, by linarith⟩
  apply (lintegral_mono' (Measure.restrict_mono hTU le_rfl) le_rfl).trans
  change squareMass f (⋃ m, U m) ≤ _
  unfold squareMass
  rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_le hUB

theorem depth_of_small_circumference {b : ℝ} (hb : 0 < b)
    (hsmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4)) :
    1 / (2 * Real.sinh (1 / 4)) < b⁻¹ := by
  rw [← one_div]
  apply one_div_lt_one_div_of_lt hb
  exact (le_mul_of_one_le_right hb.le (Real.one_le_exp_iff.mpr zero_le_one)).trans_lt hsmall

/-- The sharp angular estimate of Appendix R for the complete original tails.
The energy is that of the original surface form and is counted only once. -/
theorem actual_zero_mean_tail_mass_le (b : ℝ) (hb : 0 < b)
    (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hE : weakEnergy Γ f < ⊤) (hzero : HasZeroTailMeans C.atlas b f) :
    squareMass f (parabolicThinPart Γ (circumferenceDepth b)) ≤
      ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2)) * weakEnergy Γ f := by
  obtain ⟨gx, gy, hg⟩ := exists_gradient_of_weakEnergy_lt_top hE
  apply original_tail_mass_le_of_bands C b hb hdeep hg
  intro j m
  exact actual_zero_mean_cusp_band_mass_le Γ C.atlas j b (b⁻¹ + m) hb hdeep hG hf hg hE
    ((hzero j).mono fun _ h => h.2)


/-- The same sharp estimate in the paper's sum over closed individual
cusp tails. The actual horocycles have zero physical area. -/
theorem actual_zero_mean_closed_tail_mass_sum_le (b : ℝ) (hb : 0 < b)
    (hsmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hE : weakEnergy Γ f < ⊤) (hzero : HasZeroTailMeans C.atlas b f) :
    (∑ j : Fin C.atlas.count,
      squareMass f (closure (cuspRegion Γ (circumferenceDepth b) (C.atlas.generator j)))) ≤
        ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2)) * weakEnergy Γ f := by
  let e := circumferenceDepth b
  have he : 0 < e := depth_pos hb
  have heq : e < 1 / 4 := by
    apply Real.sinh_lt_sinh.mp
    rw [show Real.sinh e = b / 2 by simp [e, circumferenceDepth]]
    have h := le_mul_of_one_le_right hb.le (Real.one_le_exp_iff.mpr zero_le_one)
    linarith
  let T (j : Fin C.atlas.count) := cuspRegion Γ e (C.atlas.generator j)
  have hT (j : Fin C.atlas.count) : IsOpen (T j) := isOpen_cuspRegion Γ e (C.atlas.generator j)
  have hEq (j : Fin C.atlas.count) : squareMass f (closure (T j)) = squareMass f (T j) := by
    have hnull : OrbitSurface.area Γ (frontier (T j)) = 0 := by
      dsimp [T]
      rw [← WP.V5.Spectral.SourceCuspFilling.sourceCuspEquiv_region C j e]
      exact area_frontier_cuspClassRegionAt Γ e he heq _
    have hae : closure (T j) =ᵐ[OrbitSurface.area Γ] T j := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
      rw [(hT j).frontier_eq] at hx
      exact propext ⟨fun hx' => not_not.mp fun hn => hx ⟨hx', hn⟩, fun hm => subset_closure hm⟩
    unfold squareMass
    rw [Measure.restrict_congr_set hae]
  change (∑ j, squareMass f (closure (T j))) ≤ _
  simp_rw [hEq]
  have hdis : Pairwise (fun i j : Fin C.atlas.count => Disjoint (T i) (T j)) := by
    intro i j hij
    dsimp only [T]
    rw [← uniform_tail_range C i e he, ← uniform_tail_range C j e he]
    exact uniform_tails_disjoint C e he heq.le i j hij
  have hU : (⋃ j, T j) = parabolicThinPart Γ e := by
    have hcore := source_core_eq_canonical C e he
    unfold uniformCore deepParabolicTruncation at hcore
    have hregions := congrArg (fun U : Set (OrbitSurface Γ) => Uᶜ) hcore
    simpa only [compl_compl, T, uniform_tail_range C _ e he] using hregions
  have htail := actual_zero_mean_tail_mass_le C b hb (depth_of_small_circumference hb hsmall) hG hf hE hzero
  change squareMass f (parabolicThinPart Γ e) ≤ _ at htail
  simpa only [squareMass, ← hU, lintegral_iUnion (fun j => (hT j).measurableSet) hdis,
    tsum_fintype] using htail

/-- The original zero-tail-mean weak function has the claimed truncation
with exact mass loss. The test vanishes near every boundary of the actual
compact core, so its zero boundary value is obtained from its support. -/
theorem original_zero_mean_core_cutoff : ∃ B : ℝ, 0 < B ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group) →
    ∀ (f : ActualPDE.Surface C.lift.group → ℂ), MemLp f 2 (ActualPDE.surfaceArea C.lift.group) →
      weakEnergy C.lift.group f < ⊤ → HasZeroTailMeans C.atlas b f →
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    let K := ENNReal.ofReal (b ^ 2 / (4 * Real.pi ^ 2))
    ∃ v : ActualPDE.Surface C.lift.group → ℂ, MemLp v 2 (ActualPDE.surfaceArea C.lift.group) ∧
      HasCompactSupport v ∧ tsupport v ⊆ interior M ∧
      squareMass f univ ≤ squareMass v univ + K * weakEnergy C.lift.group f ∧
      weakEnergy C.lift.group v ≤ (2 + ENNReal.ofReal (2 * B ^ 2) * K) * weakEnergy C.lift.group f := by
  obtain ⟨B, hB, hcut⟩ := exists_original_weak_core_cutoff
  refine ⟨B, hB, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hfinite b hb hsmall hG f hf hE hzero
  obtain ⟨v, hv, hc, hs, hm, he⟩ := hcut C.lift.group hfinite b hb hsmall f hf hE
  have htail := actual_zero_mean_tail_mass_le C b hb (depth_of_small_circumference hb hsmall) hG hf hE hzero
  refine ⟨v, hv, hc, hs, hm.trans (add_le_add_right htail _), he.trans ?_⟩
  rw [add_mul, mul_assoc]
  gcongr

end WP.V5.Stage1.DenseCuspZero
