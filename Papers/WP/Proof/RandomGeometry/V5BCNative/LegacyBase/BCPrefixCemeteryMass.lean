import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCSurvivingTipPartition

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

open Classical in
/-- The actual finite-cell mass whose uniform mark has survived h branchings. -/
def survivorRawMass (θ : ℝ) (N h : ℕ) : ℝ≥0∞ :=
  ∑' T : Shape, if T.numLeaves = N then
    cellMeasure θ T univ * (uniformTip T).toMeasure {i | markedPrefix h T i ≠ none} else 0

open Classical in
/-- The complementary actual early-tip event, before fixed-size normalization. -/
def cemeteryRawMass (θ : ℝ) (N h : ℕ) : ℝ≥0∞ :=
  ∑' T : Shape, if T.numLeaves = N then
    cellMeasure θ T univ * (uniformTip T).toMeasure {i | markedPrefix h T i = none} else 0

theorem survivor_add_cemeteryRawMass (θ : ℝ) (N h : ℕ) :
    survivorRawMass θ N h + cemeteryRawMass θ N h = treeCoefficient N θ := by
  classical
  rw [survivorRawMass, cemeteryRawMass, ← ENNReal.tsum_add]
  apply tsum_congr
  intro T
  by_cases hT : T.numLeaves = N
  · simp only [ite_eq_left hT, ← mul_add]
    rw [uniformTip_survival_partition, uniformTip_survival_add_cemetery, mul_one]
  · simp only [ite_eq_right hT, add_zero]

theorem finitePrefixTerm_univ (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) (t : Shape) :
    finitePrefixTerm θ N c t univ = if (c.plug t).numLeaves = N then
      ((t.numLeaves : ℝ≥0∞) / N) * cellMeasure θ (c.plug t) univ else 0 := by
  classical
  unfold finitePrefixTerm
  split_ifs
  · rw [Measure.smul_apply, Measure.map_apply
      (show Measurable (fun x : Coordinates (c.plug t) ↦ (splitContext c t x).1) from
        measurable_fst.comp (splitContext c t).measurable) MeasurableSet.univ]
    simp only [preimage_univ, smul_eq_mul]
  · rfl

/-- Reindexing uses the actual whole tree c.plug t, not a second tree model. -/
theorem raw_prefix_mass_reindex (θ : ℝ) (N h : ℕ) :
    (∑' c : PrefixIndex h, finitePrefixRaw θ N c.val univ) = survivorRawMass θ N h := by
  classical
  simp only [finitePrefixRaw, Measure.sum_apply _ MeasurableSet.univ, finitePrefixTerm_univ]
  rw [← ENNReal.tsum_prod]
  let f : PrefixIndex h × Shape → ℝ≥0∞ := fun p ↦
    if (p.1.val.plug p.2).numLeaves = N then
      ((p.2.numLeaves : ℝ≥0∞) / N) * cellMeasure θ (p.1.val.plug p.2) univ else 0
  let whole : PrefixIndex h × Shape → Shape := fun p ↦ p.1.val.plug p.2
  change (∑' p, f p) = survivorRawMass θ N h
  rw [← ENNReal.tsum_fiberwise f whole]
  apply tsum_congr
  intro T
  change (∑' d : PrefixDecomposition h T, f d.val) = _
  by_cases hT : T.numLeaves = N
  · have he : ∀ d : PrefixDecomposition h T,
        f d.val = cellMeasure θ T univ * ((d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) := by
      intro d
      dsimp only [f]
      rw [d.property, ite_eq_left hT, ← hT, mul_comm]
    rw [tsum_congr he, ENNReal.tsum_mul_left, ← uniformTip_survival_partition]
    exact (ite_eq_left hT).symm
  · have he : ∀ d : PrefixDecomposition h T, f d.val = 0 := by
      intro d
      dsimp only [f]
      rw [d.property, ite_eq_right hT]
    rw [ENNReal.tsum_eq_zero.mpr he]
    exact (ite_eq_right hT).symm

/-- Mass of the same whole off-cemetery prefix measure already used in the RN theorem. -/
theorem finitePrefixOffCemetery_univ (θ : ℝ) (N h : ℕ) :
    finitePrefixOffCemetery θ N h univ = (treeCoefficient N θ)⁻¹ * survivorRawMass θ N h := by
  rw [finitePrefixOffCemetery, Measure.sum_apply _ MeasurableSet.univ]
  have he : ∀ c : PrefixIndex h,
      (finitePrefixComponent θ N c.val).map
        (@Sigma.mk (PrefixIndex h) (fun d : PrefixIndex h ↦ Coordinates (d.val.plug .nil)) c)
        univ =
        (treeCoefficient N θ)⁻¹ * finitePrefixRaw θ N c.val univ := by
    intro c
    rw [Measure.map_apply (measurable_sigma_inclusion c) MeasurableSet.univ]
    simp only [preimage_univ, finitePrefixComponent, Measure.smul_apply, smul_eq_mul]
  rw [tsum_congr he, ENNReal.tsum_mul_left, raw_prefix_mass_reindex]

/-- The cemetery term is measured from the literal early-tip event. -/
def finiteCemeteryMass (θ : ℝ) (N h : ℕ) : ℝ≥0∞ :=
  (treeCoefficient N θ)⁻¹ * cemeteryRawMass θ N h

theorem finite_prefix_total_mass (θ : ℝ) (N h : ℕ) :
    finitePrefixOffCemetery θ N h univ + finiteCemeteryMass θ N h =
      (treeCoefficient N θ)⁻¹ * treeCoefficient N θ := by
  rw [finitePrefixOffCemetery_univ, finiteCemeteryMass, ← mul_add,
    survivor_add_cemeteryRawMass]

theorem finite_prefix_mass_le_one (θ : ℝ) (N h : ℕ) :
    finitePrefixOffCemetery θ N h univ ≤ 1 := by
  calc _ ≤ finitePrefixOffCemetery θ N h univ + finiteCemeteryMass θ N h := le_self_add
    _ = (treeCoefficient N θ)⁻¹ * treeCoefficient N θ := finite_prefix_total_mass θ N h
    _ ≤ 1 := ENNReal.inv_mul_le_one _

/-- Only the ordinary fixed-size coefficient, not a wanted prefix normalization, is assumed. -/
theorem finite_prefix_mass_eq_one (θ : ℝ) (N h : ℕ)
    (h0 : treeCoefficient N θ ≠ 0) (htop : treeCoefficient N θ ≠ ∞) :
    finitePrefixOffCemetery θ N h univ + finiteCemeteryMass θ N h = 1 := by
  rw [finite_prefix_total_mass, ENNReal.inv_mul_cancel h0 htop]

end WP.V5.BC
