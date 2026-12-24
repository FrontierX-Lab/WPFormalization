import Papers.WP.Proof.Geometry.MeasuredGHPPolish.CompactAmbientLimit
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.AdjacentGluing
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.FiniteModels

/-! Completeness of the actual compact rooted measured GHP quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory TopologicalSpace Function
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

open CompactProper

private theorem ambient_cost_comp_isometry {U V : Type*} [MetricSpace U] [MetricSpace V]
    [MeasurableSpace U] [MeasurableSpace V] [BorelSpace U] [BorelSpace V]
    (X Y : CompactPointedMeasured) (f : X → U) (g : Y → U) (hf : Measurable f)
    (hg : Measurable g) (j : U → V) (hj : Isometry j) (hMeas : MeasurableEmbedding j) :
    ambientCompactGHPCost X Y (j ∘ f) (j ∘ g) = ambientCompactGHPCost X Y f g := by
  unfold ambientCompactGHPCost
  simp only [Function.comp_apply, hj.dist_eq, range_comp, hausdorffDist_image hj]
  rw [← Measure.map_map hMeas.measurable hf, ← Measure.map_map hMeas.measurable hg,
    levyProkhorovDist_map_isometry_eq j hj hMeas]

private theorem exists_mass_bound_of_prokhorov_cauchy {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (u : ℕ → FiniteMeasure Z)
    (hu : CauchySeq (fun n => LevyProkhorov.ofMeasure (u n))) :
    ∃ M : ℝ≥0, ∀ᶠ n in atTop, (u n).mass ≤ M := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨(u N).mass + 1, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hd := hN n hn N le_rfl
  change levyProkhorovDist (u n : Measure Z) (u N : Measure Z) < 1 at hd
  unfold levyProkhorovDist at hd
  have he : levyProkhorovEDist (u n : Measure Z) (u N : Measure Z) < 1 :=
    (ENNReal.toReal_lt_toReal (levyProkhorovEDist_ne_top _ _) ENNReal.one_ne_top).mp
      (by simpa only [ENNReal.toReal_one] using hd)
  have h := left_measure_le_of_levyProkhorovEDist_lt he MeasurableSet.univ
  have hBound := h.trans (add_le_add (measure_mono (subset_univ _)) le_rfl)
  rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass] at hBound
  exact_mod_cast hBound

private theorem compact_limit_of_ambient_approximation {Z : Type} [MetricSpace Z]
    [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (X : ℕ → CompactPointedMeasured) (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (hCost : ∀ n, ambientCompactGHPCost (X n) (X (n + 1)) (e n) (e (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ Y : CompactPointedMeasured,
      Tendsto (fun n => compactGHP (X n).toPointedMeasured Y.toPointedMeasured) atTop (𝓝 0) := by
  let S (n : ℕ) : NonemptyCompacts Z :=
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, ⟨_, (X n).root, rfl⟩⟩
  have hS : CauchySeq S := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    have h := hCost n
    unfold ambientCompactGHPCost at h
    change hausdorffDist (range (e n)) (range (e (n + 1))) ≤ 1 * (1 / 2 : ℝ) ^ n
    linarith [dist_nonneg (x := e n (X n).root) (y := e (n + 1) (X (n + 1)).root),
      show 0 ≤ levyProkhorovDist ((X n).measure.map (e n)) ((X (n + 1)).measure.map (e (n + 1)))
        from ENNReal.toReal_nonneg]
  obtain ⟨K, hK, hKS⟩ := exists_compact_carrier_of_hausdorff_cauchy S hS
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (n : ℕ) (x : X n) : K := ⟨e n x, hKS n (mem_range_self x)⟩
  have hf (n : ℕ) : Isometry (f n) := Isometry.of_dist_eq fun x y => (he n).dist_eq x y
  let j : K → Z := Subtype.val
  have hj : Isometry j := isometry_subtype_coe
  have hJ : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet
  have hCosts (n : ℕ) :
      ambientCompactGHPCost (X n) (X (n + 1)) (f n) (f (n + 1)) ≤ (1 / 2 : ℝ) ^ n := by
    have h := ambient_cost_comp_isometry (X n) (X (n + 1)) (f n) (f (n + 1))
      (hf n).continuous.measurable (hf (n + 1)).continuous.measurable j hj hJ
    exact h.symm.trans_le (hCost n)
  let C (n : ℕ) : NonemptyCompacts K :=
    ⟨⟨range (f n), isCompact_range (hf n).continuous⟩, ⟨_, (X n).root, rfl⟩⟩
  let p (n : ℕ) : K := f n (X n).root
  let μn (n : ℕ) : FiniteMeasure K :=
    ⟨(X n).measure.map (f n), Measure.isFiniteMeasure_map _ _⟩
  have hParts (n : ℕ) :
      dist (p n) (p (n + 1)) + dist (C n) (C (n + 1)) +
        levyProkhorovDist (μn n : Measure K) (μn (n + 1)) ≤ (1 / 2 : ℝ) ^ n :=
    hCosts n
  have hC : CauchySeq C := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    linarith [hParts n, dist_nonneg (x := p n) (y := p (n + 1)),
      show 0 ≤ levyProkhorovDist (μn n : Measure K) (μn (n + 1)) from ENNReal.toReal_nonneg]
  have hP : CauchySeq p := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    linarith [hParts n, dist_nonneg (x := C n) (y := C (n + 1)),
      show 0 ≤ levyProkhorovDist (μn n : Measure K) (μn (n + 1)) from ENNReal.toReal_nonneg]
  have hμn : CauchySeq (fun n => LevyProkhorov.ofMeasure (μn n)) := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
    change levyProkhorovDist (μn n : Measure K) (μn (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n
    linarith [hParts n, dist_nonneg (x := C n) (y := C (n + 1)),
      dist_nonneg (x := p n) (y := p (n + 1))]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hP
  obtain ⟨M, hM⟩ := exists_mass_bound_of_prokhorov_cauchy μn hμn
  obtain ⟨μ, hμ⟩ := exists_finite_prokhorov_limit_of_compact μn hμn M hM
  have hqL : q ∈ L := root_mem_of_hausdorff_tendsto C L p q hL hq
    (fun n => mem_range_self (X n).root)
  have hμL : (μ : Measure K) (L : Set K)ᶜ = 0 := by
    apply finite_measure_supported_of_hausdorff_and_prokhorov C L μn μ hL hμ
    intro n
    change (X n).measure.map (f n) (range (f n))ᶜ = 0
    rw [Measure.map_apply (hf n).continuous.measurable]
    · rw [show (f n) ⁻¹' (range (f n))ᶜ = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => hx (mem_range_self x))]
      exact measure_empty
    · exact (isCompact_range (hf n).continuous).isClosed.measurableSet.compl
  let T : Set K := L
  have hTmeas : MeasurableSet T := L.isCompact.isClosed.measurableSet
  let Y : CompactPointedMeasured :=
    { Carrier := T
      metric := inferInstance
      measurable := inferInstance
      borel := inferInstance
      root := ⟨q, hqL⟩
      measure := (μ : Measure K).comap (Subtype.val : T → K)
      compact := isCompact_iff_compactSpace.mp L.isCompact
      finite := by
        constructor
        rw [comap_subtype_coe_apply hTmeas, image_univ, Subtype.range_coe]
        exact measure_lt_top _ _ }
  let g : Y → K := Subtype.val
  have hg : Isometry g := isometry_subtype_coe
  have hY : Y.measure.map g = μ := by
    change ((μ : Measure K).comap (Subtype.val : T → K)).map Subtype.val = (μ : Measure K)
    rw [map_comap_subtype_coe hTmeas]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμL)
  have hYg : range g = (L : Set K) := Subtype.range_coe
  have hT : Tendsto (fun n => ambientCompactGHPCost (X n) Y (f n) g) atTop (𝓝 0) := by
    have hP₀ := tendsto_iff_dist_tendsto_zero.mp hq
    have hL₀ := tendsto_iff_dist_tendsto_zero.mp hL
    have hCon : (fun n => ambientCompactGHPCost (X n) Y (f n) g) =
        (fun n => dist (p n) q + dist (C n) L + levyProkhorovDist (μn n : Measure K) μ) := by
      funext n
      unfold ambientCompactGHPCost
      rw [hY, hYg]
      rfl
    rw [hCon]
    simpa only [add_zero, Function.comp_apply] using (hP₀.add hL₀).add hμ
  exact ⟨Y, squeeze_zero (fun n => compact_ghp_nonneg (X n) Y)
    (fun n => compactGHP_le_ambient_cost (X n) Y (f n) g (hf n) hg) hT⟩

/-- The metric giving the original compact GHP topology is complete. -/
theorem compactGHP_complete : letI := compactClassMetric; CompleteSpace CompactGHP := by
  let : MetricSpace CompactGHP := compactClassMetric
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  refine Metric.complete_of_convergent_controlled_sequences d (fun n => by dsimp [d]; positivity)
    (fun u hu => ?_)
  choose X hX using fun n => Quot.exists_rep (u n)
  have hAdjacent (n : ℕ) :
      compactGHP (X n).toPointedMeasured (X (n + 1)).toPointedMeasured < d n := by
    have h := hu n n (n + 1) le_rfl (Nat.le_succ _)
    change compactGHPDistance (u n) (u (n + 1)) < d n at h
    rw [← hX n, ← hX (n + 1)] at h
    exact (CompactGHPQuotient.representative_inf_eq (X n) (X (n + 1))) ▸ h
  have hCost (n : ℕ) : ∃ m : MetricSpace (X n ⊕ X (n + 1)),
      CompatibleSumMetric (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m ∧
        commonAmbientGHPCost (X n).toPointedMeasured (X (n + 1)).toPointedMeasured m < d n := by
    obtain ⟨_, ⟨m, hm, rfl⟩, hc⟩ :=
      (csInf_lt_iff (CompactMeasuredComparison.ghp_cost_set_bddBelow (X n) (X (n + 1)))
        (CompactMeasuredComparison.ghp_cost_set_nonempty (X n) (X (n + 1)))).mp (hAdjacent n)
    exact ⟨m, hm, hc⟩
  choose m hm hSmall using hCost
  obtain ⟨Z, mZ, hZ, e, he, hE⟩ := exists_simultaneous_adjacent_gluing X m hm
  let : MetricSpace Z := mZ
  let : CompleteSpace Z := hZ
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨Y, hY⟩ := compact_limit_of_ambient_approximation X e he
    (fun n => (hE n).trans_le (hSmall n).le)
  refine ⟨toCompactGHP Y, (tendsto_iff_dist_tendsto_zero).mpr ?_⟩
  apply hY.congr
  intro n
  change compactGHP (X n).toPointedMeasured Y.toPointedMeasured =
    compactGHPDistance (u n) (toCompactGHP Y)
  rw [← hX n]
  exact (CompactGHPQuotient.representative_inf_eq (X n) Y).symm

/-- The original compact measured GHP quotient is Polish. -/
theorem compactGHP_polish : PolishSpace CompactGHP := by
  let : MetricSpace CompactGHP := compactClassMetric
  let : CompleteSpace CompactGHP := compactGHP_complete
  let : SeparableSpace CompactGHP := compactGHP_separable
  infer_instance

end WP.V5.MeasuredGeometry.PolishConstruction
