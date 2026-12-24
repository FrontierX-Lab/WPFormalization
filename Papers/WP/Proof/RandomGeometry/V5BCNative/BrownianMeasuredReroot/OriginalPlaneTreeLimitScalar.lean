import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkedDistance

/-! Identify the scalar distance law of every subsequential joint limit
of the original three continuous coordinates. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev Path := C(I, ℝ)
private abbrev Distances := C(I × I, ℝ)
private abbrev Triple := (Path × Path) × Distances
private abbrev Data := (Triple × I) × ℝ

def readRoot (p : Triple × I) : ℝ := p.1.2 (0, p.2)

theorem continuous_readRoot : Continuous readRoot := by unfold readRoot; fun_prop

private def markedTail (k : ℕ) : Set Data :=
  {p | ∃ (m : ℕ) (_ : k ≤ m) (q : PlaneLabelledTree (m + 1)) (i : Fin (m + 1 + 2)),
    p = markedData m q i}

private theorem outside_null (n k : ℕ) (hk : k ≤ n) :
    (markedLaw n : Measure Data) (closure (markedTail k))ᶜ = 0 := by
  apply ((markedPMF n).toMeasure_apply_eq_zero_iff isClosed_closure.isOpen_compl.measurableSet).mpr
  apply Set.disjoint_left.mpr
  intro p hp hn
  obtain ⟨q, _, hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  obtain ⟨i, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
  exact hn (subset_closure (show markedData n q i ∈ markedTail k from ⟨n, hk, q, i, rfl⟩))

private theorem ae_limit {ψ : ℕ → ℕ} {ν : ProbabilityMeasure Data} (hψ : Tendsto ψ atTop atTop)
    (hν : Tendsto (fun n => markedLaw (ψ n)) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, p.1.2 ≠ 0 → p.2 = readRoot p.1 := by
  have h (k : ℕ) : ∀ᵐ p ∂ν.toMeasure, p ∈ closure (markedTail k) := by
    let B := (closure (markedTail k))ᶜ
    have hB : IsOpen B := isClosed_closure.isOpen_compl
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hB
    have he : (fun i => (markedLaw (ψ i) : Measure Data) B) =ᶠ[atTop] fun _ => 0 :=
      (hψ.eventually (eventually_ge_atTop k)).mono fun n hn => outside_null _ _ hn
    rw [liminf_congr he, liminf_const] at h
    exact ae_iff.mpr (le_antisymm h bot_le)
  filter_upwards [ae_all_iff.mpr h] with p hp ht
  have h' (n : ℕ) : ∃ (m : ℕ) (q : PlaneLabelledTree (m + 1)) (i : Fin (m + 1 + 2)),
      n ≤ m ∧ dist (markedData m q i) p < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨m, hm, q, i, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hp n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨m, q, i, hm, (dist_comm _ _).trans_lt hd⟩
  choose m q i hm hi using h'
  refine markedData_limit (q := q) (i := i) (tendsto_atTop_mono hm tendsto_id) ?_ ht
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hi n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem exists_triple_limit :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure Triple), StrictMono φ ∧
      Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ) := by
  have h : IsCompact (closure (range planeTripleLaw)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply planeTriple_tight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self _
  obtain ⟨μ, _, φ, hφ, hμ⟩ := h.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, μ, hφ, hμ⟩

private theorem exists_marked_subseq {f : ℕ → ProbabilityMeasure Data}
    {α : ProbabilityMeasure (Triple × I)} {β : ProbabilityMeasure ℝ}
    (hα : Tendsto (fun n => (f n).map Prod.fst) atTop (𝓝 α))
    (hβ : Tendsto (fun n => (f n).map Prod.snd) atTop (𝓝 β)) :
    ∃ (k : ℕ → ℕ) (ν : ProbabilityMeasure Data), StrictMono k ∧
      Tendsto (f ∘ k) atTop (𝓝 ν) ∧ ν.map Prod.fst = α ∧ ν.map Prod.snd = β := by
  have h : IsCompact (closure (range f)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_of_isCompact_closure hα.isCompact_insert_range.closure).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, Or.inr (mem_range_self n), rfl⟩
    · apply (isTightMeasureSet_of_isCompact_closure hβ.isCompact_insert_range.closure).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, Or.inr (mem_range_self n), rfl⟩
  obtain ⟨ν, _, k, hk, hν⟩ := h.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨k, ν, hk, hν,
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      continuous_fst) (hα.comp hk.tendsto_atTop),
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      continuous_snd) (hβ.comp hk.tendsto_atTop)⟩

/-- At an independent Lebesgue time, every limiting graph metric has the
negative minimum law of the normalized Brownian snake. -/
theorem triple_limit_scalar {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    (μ.prod unitTimeLaw).map readRoot = unitMinimumLaw := by
  have h₁ : Tendsto (fun n => (markedLaw (φ n)).map Prod.fst) atTop (𝓝 (μ.prod unitTimeLaw)) := by
    simp_rw [markedLaw_fst]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hμ.prodMk_nhds (rankTimeLaw_limit.comp ((tendsto_add_atTop_nat 2).comp hφ)))
  have h₂ : Tendsto (fun n => (markedLaw (φ n)).map Prod.snd) atTop (𝓝 unitMinimumLaw) := by
    simp_rw [markedLaw_snd]
    exact original_zeroRankLaw_minimum_limit.comp hφ
  obtain ⟨k, ν, hk, hν, hA, hB⟩ := exists_marked_subseq (f := markedLaw ∘ φ) h₁ h₂
  have hzero : ∀ᵐ p ∂ν.toMeasure, p.1.2 ≠ 0 := by
    have he : ν.toMeasure.map (fun p : Data => p.1.2) = (volume : Measure I) := by
      rw [show (fun p : Data => p.1.2) = Prod.snd ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_snd measurable_fst]
      exact congrArg ProbabilityMeasure.toMeasure (show (ν.map Prod.fst).map Prod.snd = _
        from hA ▸ (ProbabilityMeasure.map_snd_prod μ unitTimeLaw))
    refine ae_of_ae_map measurable_fst.snd.aemeasurable (p := fun t : I => t ≠ 0) ?_
    rw [he]
    rw [ae_iff]
    simp only [not_not]
    rw [show {a : I | a = 0} = {(0 : I)} from Set.ext fun _ => Iff.rfl, measure_singleton]
  have he : (readRoot ∘ Prod.fst) =ᵐ[ν.toMeasure] (Prod.snd : Data → ℝ) := by
    filter_upwards [hzero, ae_limit (ψ := φ ∘ k) (hφ.comp hk.tendsto_atTop) hν] with p hp h
    exact (h hp).symm
  rw [← hA, ← hB, ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_readRoot.measurable measurable_fst]
  exact Measure.map_congr he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
