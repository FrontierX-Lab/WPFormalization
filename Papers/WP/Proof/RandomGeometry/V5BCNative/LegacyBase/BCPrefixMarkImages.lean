import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCoding

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

/-- The actual uniform tip is the equal-weight finite sum, before any prefix is read. -/
theorem uniformTip_eq_sum_dirac (T : Shape) :
    (uniformTip T).toMeasure = (T.numLeaves : ℝ≥0∞)⁻¹ •
      Measure.sum (fun i : Fin T.numLeaves ↦ Measure.dirac i) := by
  rw [← Measure.sum_smul_dirac (uniformTip T).toMeasure]
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.smul_apply, Measure.sum_apply _ hS, smul_eq_mul]
  have he : ∀ i : Fin T.numLeaves,
      (uniformTip T).toMeasure {i} = (T.numLeaves : ℝ≥0∞)⁻¹ := by
    intro i
    simp [uniformTip]
  simp_rw [Measure.smul_apply, smul_eq_mul, he]
  exact ENNReal.tsum_mul_left

/-- Product sampling followed by a measurable map really averages the original tip marks. -/
theorem map_prod_uniformTip {A : Type*} [MeasurableSpace A] (T : Shape)
    (μ : Measure (Coordinates T)) [SFinite μ] (f : Coordinates T × Fin T.numLeaves → A)
    (hf : Measurable f) : (μ.prod (uniformTip T).toMeasure).map f =
      (T.numLeaves : ℝ≥0∞)⁻¹ •
        Measure.sum (fun i : Fin T.numLeaves ↦ μ.map (fun x ↦ f (x, i))) := by
  rw [uniformTip_eq_sum_dirac, Measure.prod_smul_right, Measure.map_smul _ hf.aemeasurable,
    Measure.prod_sum_right, Measure.map_sum hf.aemeasurable]
  congr 1
  apply congrArg Measure.sum
  funext i
  rw [Measure.prod_dirac, Measure.map_map hf
    (show Measurable (fun x : Coordinates T ↦ (x, i)) from
      measurable_id.prodMk measurable_const)]
  rfl

/-- All surviving original marks give exactly the existing splitContext coordinate maps. -/
theorem prefix_surviving_maps (h : ℕ) (T : Shape) (μ : Measure (Coordinates T)) :
    Measure.sum (fun i : {i : Fin T.numLeaves // markedPrefix h T i ≠ none} ↦
      μ.map (fun x ↦ prefixCode h T x i.val)) =
      Measure.sum (fun d : PrefixDecomposition h T ↦
        (d.val.2.numLeaves : ℝ≥0∞) • μ.map (fun x ↦
          Sum.inr (⟨d.val.1, decompositionCoordinates h T d x⟩ : PrefixSpace h))) := by
  classical
  rw [← Measure.sum_comp_equiv (survivingTipEquiv h T)]
  have he : ∀ q : Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves,
      μ.map (fun x ↦ prefixCode h T x (survivingTipEquiv h T q).val) =
        μ.map (fun x ↦ Sum.inr (⟨q.1.val.1,
          decompositionCoordinates h T q.1 x⟩ : PrefixSpace h)) := by
    intro q
    apply congrArg (fun f : Coordinates T → PrefixWithCemetery h ↦ μ.map f)
    funext x
    exact prefixCode_decomposition h T q.1 q.2 x
  ext S hS
  simp only [Measure.sum_apply _ hS, Function.comp_apply]
  simp_rw [he]
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro d
  simp only [Measure.smul_apply, smul_eq_mul, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The literal dead marks contribute the constant cemetery map. -/
theorem prefix_cemetery_maps (h : ℕ) (T : Shape) (μ : Measure (Coordinates T)) :
    Measure.sum (fun i : {i : Fin T.numLeaves // ¬ markedPrefix h T i ≠ none} ↦
      μ.map (fun x ↦ prefixCode h T x i.val)) =
      (Fintype.card {i : Fin T.numLeaves // markedPrefix h T i = none} : ℝ≥0∞) •
        (μ univ • Measure.dirac (Sum.inl () : PrefixWithCemetery h)) := by
  classical
  have he : ∀ i : {i : Fin T.numLeaves // ¬ markedPrefix h T i ≠ none},
      μ.map (fun x ↦ prefixCode h T x i.val) = μ univ •
        Measure.dirac (Sum.inl () : PrefixWithCemetery h) := by
    intro i
    have hi : markedPrefix h T i.val = none := not_ne_iff.mp i.property
    have hc : (fun x ↦ prefixCode h T x i.val) = fun _ ↦ (Sum.inl () : PrefixWithCemetery h) :=
      funext fun x ↦ prefixCode_cemetery h T x i.val hi
    rw [hc, Measure.map_const]
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul]
  simp_rw [he]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    not_ne_iff]

/-- The product-cell pushforward has exactly one term for each actual prefix decomposition. -/
theorem prefix_cell_pushforward (h : ℕ) (T : Shape) (μ : Measure (Coordinates T))
    [SFinite μ] :
    (μ.prod (uniformTip T).toMeasure).map
      (fun p : Coordinates T × Fin T.numLeaves ↦ prefixCode h T p.1 p.2) =
      Measure.sum (fun d : PrefixDecomposition h T ↦
        ((d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) • μ.map (fun x ↦
          Sum.inr (⟨d.val.1, decompositionCoordinates h T d x⟩ : PrefixSpace h))) +
      ((uniformTip T).toMeasure {i | markedPrefix h T i = none}) •
        (μ univ • Measure.dirac (Sum.inl () : PrefixWithCemetery h)) := by
  classical
  rw [map_prod_uniformTip T μ _ (measurable_prefixCode h T),
    ← Measure.sum_add_sum_compl {i : Fin T.numLeaves | markedPrefix h T i ≠ none}]
  change (T.numLeaves : ℝ≥0∞)⁻¹ •
    ((Measure.sum fun i : {i : Fin T.numLeaves // markedPrefix h T i ≠ none} ↦
        μ.map (fun x ↦ prefixCode h T x i.val)) +
      Measure.sum fun i : {i : Fin T.numLeaves // ¬ markedPrefix h T i ≠ none} ↦
        μ.map (fun x ↦ prefixCode h T x i.val)) = _
  rw [prefix_surviving_maps, prefix_cemetery_maps, smul_add]
  congr 1
  · ext S hS
    rw [Measure.smul_apply, Measure.sum_apply _ hS, smul_eq_mul,
      Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro d
    simp only [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ac_rfl
  · rw [smul_smul, uniformTip, PMF.toMeasure_uniformOfFintype_apply _
      (Set.to_countable _).measurableSet, Fintype.card_fin]
    congr 1
    exact mul_comm _ _

end WP.V5.BC
