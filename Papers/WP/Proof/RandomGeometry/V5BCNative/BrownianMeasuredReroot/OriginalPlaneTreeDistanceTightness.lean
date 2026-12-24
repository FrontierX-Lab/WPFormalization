import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceCompact

/-! Tightness on the triple of continuous coordinates. Every weak limit
has the genuine snake marginal and is supported on limits of actual trees. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev Path := C(I, ℝ)
private abbrev Distances := C(I × I, ℝ)
private abbrev Triple := (Path × Path) × Distances

private theorem distance_tail (n : ℕ) {K : Set Path} (hK : IsCompact K) :
    (planeTripleLaw n : Measure Triple).snd (closure (overLabels K))ᶜ ≤
      (planeLabelPathLaw (scale (n + 1)) n : Measure Path) Kᶜ := by
  let A := PlaneLabelledTree (n + 1)
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let f : A → Triple := planeTriple (Nat.succ_pos n)
  let z : A → Path := planeLabelPath (Nat.succ_pos n) (scale (n + 1))
  let p := uniformPlaneLabelledTree (n + 1)
  let B := closure (overLabels K)
  have hB : MeasurableSet Bᶜ := isClosed_closure.isOpen_compl.measurableSet
  have hf := measurable_of_countable f
  have hz := measurable_of_countable z
  change (p.map f).toMeasure.map Prod.snd Bᶜ ≤ (p.map z).toMeasure Kᶜ
  rw [Measure.map_apply measurable_snd hB, ← PMF.toMeasure_map _ _ hf,
    ← PMF.toMeasure_map _ _ hz, Measure.map_apply hf (measurable_snd hB),
    Measure.map_apply hz hK.isClosed.isOpen_compl.measurableSet]
  exact measure_mono fun q hq h => hq (subset_closure (show (f q).2 ∈ overLabels K from
    ⟨n, q, h, rfl⟩))

theorem planeTriple_tight :
    IsTightMeasureSet (range fun n => (planeTripleLaw n : Measure Triple)) := by
  apply IsTightMeasureSet.prodMk
  · apply planePair_tight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [planeTripleLaw_fst]
    exact mem_range_self _
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    tight_plane_label_path ε hε
  refine ⟨_, compact_overLabels hK, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact (distance_tail n hK).trans (htail _ (mem_range_self n))

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

theorem triple_limit_pair (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    μ.map Prod.fst = unitSnakePairLaw := by
  have he (n : ℕ) : (planeTripleLaw n).map Prod.fst = planePairLaw n :=
    ProbabilityMeasure.toMeasure_injective (planeTripleLaw_fst n)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst
  simp_rw [he] at h
  exact tendsto_nhds_unique h (original_planePairLaw_limit.comp hφ)

private def tailSet (k : ℕ) : Set Triple :=
  {p | ∃ (m : ℕ) (_ : k ≤ m) (q : PlaneLabelledTree (m + 1)),
    p = planeTriple (Nat.succ_pos m) q}

private theorem outside_tail_null (n k : ℕ) (hk : k ≤ n) :
    (planeTripleLaw n : Measure Triple) (closure (tailSet k))ᶜ = 0 := by
  let A := PlaneLabelledTree (n + 1)
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let f : A → Triple := planeTriple (Nat.succ_pos n)
  let B := (closure (tailSet k))ᶜ
  have hB : MeasurableSet B := isClosed_closure.isOpen_compl.measurableSet
  have hf := measurable_of_countable f
  change ((uniformPlaneLabelledTree (n + 1)).map f).toMeasure B = 0
  rw [← PMF.toMeasure_map _ _ hf, Measure.map_apply hf hB]
  have he : f ⁻¹' B = ∅ := eq_empty_iff_forall_notMem.mpr fun q h =>
    h (subset_closure (show f q ∈ tailSet k from ⟨n, hk, q, rfl⟩))
  rw [he, measure_empty]

private theorem ae_tail_closure (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) (k : ℕ) :
    ∀ᵐ p ∂μ.toMeasure, p ∈ closure (tailSet k) := by
  let B := (closure (tailSet k))ᶜ
  have hB : IsOpen B := isClosed_closure.isOpen_compl
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hB
  have he : (fun i => (planeTripleLaw (φ i) : Measure Triple) B) =ᶠ[atTop] fun _ => 0 :=
    (hφ.eventually (eventually_ge_atTop k)).mono fun n hn => outside_tail_null _ _ hn
  rw [liminf_congr he, liminf_const] at h
  exact ae_iff.mpr (le_antisymm h bot_le)

theorem ae_approximating_triples (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ p ∂μ.toMeasure, ∃ (m : ℕ → ℕ) (q : ∀ n, PlaneLabelledTree (m n + 1)),
      Tendsto m atTop atTop ∧ Tendsto (fun n => planeTriple (Nat.succ_pos (m n)) (q n))
        atTop (𝓝 p) := by
  filter_upwards [ae_all_iff.mpr (ae_tail_closure hφ hμ)] with p hp
  have h (n : ℕ) : ∃ (m : ℕ) (q : PlaneLabelledTree (m + 1)),
      n ≤ m ∧ dist (planeTriple (Nat.succ_pos m) q) p < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨m, hm, q, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hp n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨m, q, hm, (dist_comm _ _).trans_lt hd⟩
  choose m q hm hq using h
  refine ⟨m, q, tendsto_atTop_mono hm tendsto_id, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hq n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
