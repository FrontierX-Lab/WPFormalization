import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.StrictBoundary
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Giry measurability of the two fixed BC kernels. The proof expands the
actual countable angle-cell sum and the two-orientation counting measure; it
does not assume critical probability normalization or finite kernel mass. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

@[fun_prop]
theorem measurable_Fcrit : Measurable Fcrit := by
  rw [← show WP.V5.BC.criticalF = Fcrit from funext legacy_F]
  exact WP.V5.BC.continuous_criticalF.measurable

@[fun_prop]
theorem measurable_H : Measurable H := by
  rw [← show WP.V5.BC.criticalH = H from funext legacy_H]
  exact WP.V5.BC.continuous_criticalH.measurable

theorem measurableSet_admissible_joint (s : Shape) :
    MeasurableSet {q : ℝ × Coordinates s | Admissible q.1 s q.2} := by
  have heq : {q : ℝ × Coordinates s | WP.V5.BC.Admissible q.1 s q.2} =
      {q : ℝ × Coordinates s | Admissible q.1 s q.2} := by
    ext q
    exact legacy_admissible _ _ _
  rw [← heq]
  exact WP.V5.BC.measurableSet_admissible_joint s

/-- The dependence on root type in the canonical restricted Lebesgue cell. -/
theorem measurable_cellMeasure (s : Shape) : Measurable (fun θ => cellMeasure θ s) := by
  letI : SigmaFinite (angleVolume s) := by
    change SigmaFinite (WP.V5.BC.angleVolume s)
    infer_instance
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hdom : MeasurableSet {q : ℝ × Coordinates s | q.2 ∈ A ∧ Admissible q.1 s q.2} :=
    (hA.preimage measurable_snd).inter (measurableSet_admissible_joint s)
  have hm := measurable_measure_prodMk_left (ν := angleVolume s) hdom
  convert hm using 1
  funext θ
  rw [cellMeasure, Measure.restrict_apply hA]
  rfl

/-- Canonical critical Boltzmann law as its actual weighted angle-cell sum. -/
theorem measurable_criticalTreeMeasure : Measurable criticalTreeMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [criticalTreeMeasure, Measure.smul_apply, Measure.sum_apply _ hA, smul_eq_mul]
  apply (measurable_Fcrit.ennreal_ofReal.inv).mul
  apply Measurable.tsum
  intro s
  simp only [Measure.smul_apply, Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hA,
    smul_eq_mul]
  exact ((Measure.measurable_coe ((WP.V5.BC.measurable_sigma_inclusion s) hA)).comp
    (measurable_cellMeasure s)).const_mul _

/-- Moving the split pair into the output is handled by actual Lebesgue
sections of each finite cell; no arbitrary/s-finite variable kernel is assumed. -/
theorem measurable_attachSideTree : Measurable (fun ab : ℝ × ℝ =>
    (criticalTreeMeasure ab.1).map (fun t => (ab, t))) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have heval (ab : ℝ × ℝ) :
      ((criticalTreeMeasure ab.1).map (fun t => (ab, t))) A =
        (ENNReal.ofReal (Fcrit ab.1))⁻¹ *
          ∑' s : Shape, ENNReal.ofReal xiCrit ^ s.numLeaves *
            ((cellMeasure ab.1 s).map (Sigma.mk s)) ((fun t => (ab, t)) ⁻¹' A) := by
    have hf : Measurable (fun t : FiniteTree => (ab, t)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hf hA, criticalTreeMeasure,
      Measure.smul_apply, Measure.sum_apply _ (hf hA)]
    simp only [smul_eq_mul, Measure.smul_apply]
  change Measurable (fun ab : ℝ × ℝ => ((criticalTreeMeasure ab.1).map (fun t => (ab, t))) A)
  simp_rw [heval]
  apply ((measurable_Fcrit.comp measurable_fst).ennreal_ofReal.inv).mul
  apply Measurable.tsum
  intro s
  letI : SigmaFinite (angleVolume s) := by
    change SigmaFinite (WP.V5.BC.angleVolume s)
    infer_instance
  have hmap : Measurable (fun q : (ℝ × ℝ) × Coordinates s =>
      (q.1, (⟨s, q.2⟩ : FiniteTree))) :=
    measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion s).comp measurable_snd)
  have hcell : MeasurableSet {q : (ℝ × ℝ) × Coordinates s | Admissible q.1.1 s q.2} :=
    (measurableSet_admissible_joint s).preimage
      (measurable_fst.fst.prodMk measurable_snd)
  have hdom := (hA.preimage hmap).inter hcell
  have hm := measurable_measure_prodMk_left (ν := angleVolume s) hdom
  have heq : (fun ab : ℝ × ℝ =>
      (cellMeasure ab.1 s).map (Sigma.mk s) ((fun t => (ab, t)) ⁻¹' A)) =
      (fun ab => angleVolume s (Prod.mk ab ⁻¹'
        {q : (ℝ × ℝ) × Coordinates s | (q.1, (⟨s, q.2⟩ : FiniteTree)) ∈ A ∧
          Admissible q.1.1 s q.2})) := by
    funext ab
    have hf : Measurable (fun t : FiniteTree => (ab, t)) := measurable_const.prodMk measurable_id
    have hpre := hf hA
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion s) hpre, cellMeasure,
      Measure.restrict_apply ((WP.V5.BC.measurable_sigma_inclusion s) hpre)]
    rfl
  have hm' : Measurable (fun ab : ℝ × ℝ =>
      (cellMeasure ab.1 s).map (Sigma.mk s) ((fun t => (ab, t)) ⁻¹' A)) := by
    rw [heq]
    exact hm
  exact hm'.const_mul _

@[fun_prop]
theorem measurable_splitAngleMeasure : Measurable splitAngleMeasure := by
  apply measurable_withDensity
  have hs : Measurable (fun q : ℝ × (ℝ × ℝ) => q.2.1 + q.2.2) := by fun_prop
  have hdom : MeasurableSet {q : ℝ × (ℝ × ℝ) |
      0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1 < q.2.1 + q.2.2 ∧ q.2.1 + q.2.2 < Real.pi} :=
    (measurableSet_le measurable_const measurable_snd.fst).inter
      ((measurableSet_le measurable_const measurable_snd.snd).inter
      ((measurableSet_lt measurable_fst hs).inter (measurableSet_lt hs measurable_const)))
  have hd : Measurable (fun q : ℝ × (ℝ × ℝ) => orientedSplitDensity q.1 q.2.1 q.2.2) := by
    unfold orientedSplitDensity
    exact Measurable.ite hdom
      (((measurable_Fcrit.comp measurable_snd.fst).mul
        (measurable_H.comp measurable_snd.snd)).div (measurable_H.comp measurable_fst))
      measurable_const
  exact hd.ennreal_ofReal

/-- Count on the finite orientation type permits this statement even without
assuming an s-finite law in the right factor. -/
theorem measurable_countBool_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : A → Measure B} (hμ : Measurable μ) :
    Measurable (fun a => (Measure.count : Measure Bool).prod (μ a)) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have heq : (fun a => ((Measure.count : Measure Bool).prod (μ a)) S) =
      fun a => ∑' b : Bool, μ a (Prod.mk b ⁻¹' S) := by
    funext a
    rw [Measure.prod_def, Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      lintegral_count]
    apply tsum_congr
    intro b
    exact Measure.map_apply measurable_prodMk_left hS
  rw [heq]
  exact Measurable.tsum fun b =>
    (Measure.measurable_coe (measurable_prodMk_left hS)).comp hμ

/-- Both precise kernel measurability obligations, now proved on literal sums
and binds, with no probability-normalization premise. -/
theorem ordinary_kernel_measurability :
    Measurable criticalTreeMeasure ∧ Measurable spineStepMeasure := by
  refine ⟨measurable_criticalTreeMeasure, ?_⟩
  exact measurable_countBool_prod
    ((Measure.measurable_bind' measurable_attachSideTree).comp measurable_splitAngleMeasure)

end WP.V5.Brownian.BC.Common.Followup
