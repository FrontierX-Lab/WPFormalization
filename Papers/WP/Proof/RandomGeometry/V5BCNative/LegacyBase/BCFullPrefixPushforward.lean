import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixMarkImages

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

def prefixInclusion (h : ℕ) (c : PrefixIndex h) (p : Coordinates (c.val.plug .nil)) :
    PrefixWithCemetery h := Sum.inr ⟨c, p⟩

@[fun_prop]
theorem measurable_prefixInclusion (h : ℕ) (c : PrefixIndex h) :
    Measurable (prefixInclusion h c) :=
  measurable_inr.comp (measurable_sigma_inclusion c)

/-- The old finite term, embedded in the same whole prefix carrier. -/
def prefixTermImage (θ : ℝ) (N h : ℕ) (c : PrefixIndex h) (t : Shape) :
    Measure (PrefixWithCemetery h) := (finitePrefixTerm θ N c.val t).map (prefixInclusion h c)

open Classical in
theorem prefixTermImage_eq (θ : ℝ) (N h : ℕ) (c : PrefixIndex h) (t : Shape) :
    prefixTermImage θ N h c t = if (c.val.plug t).numLeaves = N then
      ((t.numLeaves : ℝ≥0∞) / N) • (cellMeasure θ (c.val.plug t)).map
        (fun x ↦ prefixInclusion h c (splitContext c.val t x).1) else 0 := by
  classical
  rw [prefixTermImage, finitePrefixTerm]
  split_ifs
  · rw [Measure.map_smul _ (measurable_prefixInclusion h c).aemeasurable,
      Measure.map_map (measurable_prefixInclusion h c)
        (show Measurable (fun x : Coordinates (c.val.plug t) ↦
          (splitContext c.val t x).1) from
          measurable_fst.comp (splitContext c.val t).measurable)]
    rfl
  · exact Measure.map_zero _

/-- The existing normalized prefix measure is the sum of these actual term images. -/
theorem finitePrefixLaw_eq_term_images (θ : ℝ) (N h : ℕ) :
    finitePrefixLaw θ N h =
      (treeCoefficient N θ)⁻¹ • Measure.sum (fun c : PrefixIndex h ↦
        Measure.sum (prefixTermImage θ N h c)) +
      finiteCemeteryMass θ N h • Measure.dirac (Sum.inl ()) := by
  rw [finitePrefixLaw]
  congr 1
  ext S hS
  rw [Measure.map_apply measurable_inr hS, finitePrefixOffCemetery,
    Measure.sum_apply _ (measurable_inr hS), Measure.smul_apply,
    Measure.sum_apply _ hS, smul_eq_mul, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro c
  rw [Measure.map_apply (measurable_sigma_inclusion c) (measurable_inr hS),
    finitePrefixComponent, Measure.smul_apply, smul_eq_mul,
    finitePrefixRaw, Measure.sum_apply _
      ((measurable_sigma_inclusion c) (measurable_inr hS)),
    Measure.sum_apply _ hS]
  congr 1
  apply tsum_congr
  intro t
  exact (Measure.map_apply (measurable_prefixInclusion h c) hS).symm

open Classical in
/-- The actual product cell after applying its literal h-prefix code. -/
def wholeCellPrefixImage (θ : ℝ) (N h : ℕ) (T : Shape) : Measure (PrefixWithCemetery h) :=
  if T.numLeaves = N then ((cellMeasure θ T).prod (uniformTip T).toMeasure).map
    (fun p : Coordinates T × Fin T.numLeaves ↦ prefixCode h T p.1 p.2) else 0

open Classical in
/-- The survivor contribution, indexed by the original whole shape and actual decompositions. -/
def wholeCellSurvivorImage (θ : ℝ) (N h : ℕ) (T : Shape) : Measure (PrefixWithCemetery h) :=
  Measure.sum fun d : PrefixDecomposition h T ↦ if T.numLeaves = N then
    ((d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) • (cellMeasure θ T).map (fun x ↦
      Sum.inr (⟨d.val.1, decompositionCoordinates h T d x⟩ : PrefixSpace h)) else 0

open Classical in
/-- The cemetery contribution is still the actual original uniform-tip event. -/
def wholeCellCemeteryImage (θ : ℝ) (N h : ℕ) (T : Shape) : Measure (PrefixWithCemetery h) :=
  if T.numLeaves = N then
    ((uniformTip T).toMeasure {i | markedPrefix h T i = none}) •
      (cellMeasure θ T univ • Measure.dirac (Sum.inl ())) else 0

theorem wholeCellPrefixImage_split (θ : ℝ) (N h : ℕ) (T : Shape) :
    wholeCellPrefixImage θ N h T =
      wholeCellSurvivorImage θ N h T + wholeCellCemeteryImage θ N h T := by
  classical
  let _ : IsFiniteMeasure (cellMeasure θ T) := ⟨cellMeasure_univ_lt_top θ T⟩
  by_cases hT : T.numLeaves = N
  · simp only [wholeCellPrefixImage, wholeCellSurvivorImage, wholeCellCemeteryImage,
      ite_eq_left hT]
    exact prefix_cell_pushforward h T (cellMeasure θ T)
  · simp only [wholeCellPrefixImage, wholeCellSurvivorImage, wholeCellCemeteryImage,
      ite_eq_right hT, Measure.sum_zero, add_zero]

/-- Literal equality of whole-shape fibers transports the original coordinate array too. -/
theorem decomposition_term_image (θ : ℝ) (N h : ℕ) (T : Shape)
    (d : PrefixDecomposition h T) :
    (if T.numLeaves = N then
      ((d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) • (cellMeasure θ T).map (fun x ↦
        Sum.inr (⟨d.val.1, decompositionCoordinates h T d x⟩ : PrefixSpace h)) else 0) =
      prefixTermImage θ N h d.val.1 d.val.2 := by
  classical
  rcases d with ⟨⟨c, t⟩, rfl⟩
  rw [prefixTermImage_eq]
  by_cases hs : (c.val.plug t).numLeaves = N
  · simp only [ite_eq_left hs]
    rw [hs]
    rfl
  · simp only [ite_eq_right hs]

/-- Genuine whole-tree fiber reindexing of the same survivor maps. -/
theorem whole_survivor_images_reindex (θ : ℝ) (N h : ℕ) :
    Measure.sum (wholeCellSurvivorImage θ N h) =
      Measure.sum (fun c : PrefixIndex h ↦ Measure.sum (prefixTermImage θ N h c)) := by
  classical
  ext S hS
  simp only [Measure.sum_apply _ hS, wholeCellSurvivorImage]
  simp_rw [decomposition_term_image]
  rw [← ENNReal.tsum_prod]
  exact ENNReal.tsum_fiberwise
    (fun p : PrefixIndex h × Shape ↦ prefixTermImage θ N h p.1 p.2 S)
    (fun p ↦ p.1.val.plug p.2)

/-- The sum of original dead-mark masses is exactly the previous cemetery mass. -/
theorem whole_cemetery_images_sum (θ : ℝ) (N h : ℕ) :
    Measure.sum (wholeCellCemeteryImage θ N h) =
      cemeteryRawMass θ N h • Measure.dirac (Sum.inl ()) := by
  classical
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul, cemeteryRawMass,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro T
  by_cases hT : T.numLeaves = N
  · simp only [wholeCellCemeteryImage, ite_eq_left hT, Measure.smul_apply, smul_eq_mul]
    ac_rfl
  · simp [wholeCellCemeteryImage, hT]

/-- Raw original marked-tree prefix images are exactly the old term images plus cemetery. -/
theorem whole_prefix_images_sum (θ : ℝ) (N h : ℕ) :
    Measure.sum (wholeCellPrefixImage θ N h) =
      Measure.sum (fun c : PrefixIndex h ↦ Measure.sum (prefixTermImage θ N h c)) +
      cemeteryRawMass θ N h • Measure.dirac (Sum.inl ()) := by
  have he := fun T ↦ wholeCellPrefixImage_split θ N h T
  rw [congrArg Measure.sum (funext he), ← Measure.sum_add_sum,
    whole_survivor_images_reindex, whole_cemetery_images_sum]

/-- Pushforward of the actual ordinary marked-tree probability by the actual h-prefix code. -/
theorem finiteMarkedTreeLaw_prefix_pushforward (θ : ℝ) (N h : ℕ) :
    (finiteMarkedTreeLaw θ N).map (fullPrefixCode h) = finitePrefixLaw θ N h := by
  classical
  rw [finiteMarkedTreeLaw, Measure.map_smul _ (measurable_fullPrefixCode h).aemeasurable,
    Measure.map_sum (measurable_fullPrefixCode h).aemeasurable]
  have he : ∀ T : Shape,
      (if T.numLeaves = N then
        ((cellMeasure θ T).prod (uniformTip T).toMeasure).map
          (@Sigma.mk Shape (fun t : Shape ↦ Coordinates t × Fin t.numLeaves) T) else 0).map
        (fullPrefixCode h) = wholeCellPrefixImage θ N h T := by
    intro T
    by_cases hT : T.numLeaves = N
    · rw [ite_eq_left hT, wholeCellPrefixImage, ite_eq_left hT,
        Measure.map_map (measurable_fullPrefixCode h) (measurable_sigma_inclusion T)]
      rfl
    · simp only [ite_eq_right hT, Measure.map_zero, wholeCellPrefixImage]
  rw [congrArg Measure.sum (funext he), whole_prefix_images_sum, smul_add,
    smul_smul, ← finiteCemeteryMass, finitePrefixLaw_eq_term_images]

/-- Consequently the whole surviving likelihood and cemetery apply to the actual sampled tree. -/
theorem finiteMarkedTreeLaw_prefix_RN (θ : ℝ) (N h : ℕ) :
    (finiteMarkedTreeLaw θ N).map (fullPrefixCode h) =
      ((infinitePrefixMeasure θ h).withDensity (prefixLikelihoodOnSpace θ N h)).map Sum.inr +
      finiteCemeteryMass θ N h • Measure.dirac (Sum.inl ()) := by
  rw [finiteMarkedTreeLaw_prefix_pushforward, finitePrefixLaw, finite_infinite_full_prefix_RN]

/-- The global cemetery state is exactly the original algorithm's early-tip outcome. -/
theorem fullPrefixCode_cemetery_iff (h : ℕ) (q : FullMarkedCellSpace) :
    fullPrefixCode h q = Sum.inl () ↔ markedPrefix h q.1 q.2.2 = none := by
  classical
  unfold fullPrefixCode prefixCode
  split_ifs with hi
  · exact iff_of_true rfl hi
  · exact iff_of_false (by simp) hi

/-- The actual sampled-tree prefix is a probability without an extra prefix-law hypothesis. -/
theorem actual_marked_prefix_probability (θ : ℝ) (N h : ℕ)
    (hθ : 0 ≤ θ ∧ θ < Real.pi) (hN : 0 < N) :
    IsProbabilityMeasure ((finiteMarkedTreeLaw θ N).map (fullPrefixCode h)) := by
  rw [finiteMarkedTreeLaw_prefix_pushforward]
  exact finitePrefixLaw_probability θ N h hθ hN

/-- The zero prefix always survives, including a whole tree consisting of one edge. -/
theorem fullPrefixCode_depth_zero (q : FullMarkedCellSpace) :
    fullPrefixCode 0 q ≠ Sum.inl () := by
  rw [ne_eq, fullPrefixCode_cemetery_iff]
  exact Option.some_ne_none _

end WP.V5.BC
