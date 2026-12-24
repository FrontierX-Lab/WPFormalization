import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals

/-! Compactness of the coupling keeps both re-encodings on one probability
space, with both sampled times independent of their own continuous code. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

private abbrev Triple := (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)
private abbrev Joint := Observation × Observation

private def tailSet (k : ℕ) : Set Joint :=
  {p | ∃ (m : ℕ) (_ : k ≤ m) (x : Input m), p = pair m x}

private theorem outside_null (n k : ℕ) (hk : k ≤ n) :
    (law n : Measure Joint) (closure (tailSet k))ᶜ = 0 := by
  apply ((pmf n).toMeasure_apply_eq_zero_iff isClosed_closure.isOpen_compl.measurableSet).mpr
  apply Set.disjoint_left.mpr
  intro p hp hn
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact hn (subset_closure (show pair n x ∈ tailSet k from ⟨n, hk, x, rfl⟩))

theorem ae_pairs {ψ : ℕ → ℕ} {ν : ProbabilityMeasure Joint} (hψ : Tendsto ψ atTop atTop)
    (hν : Tendsto (fun n => law (ψ n)) atTop (𝓝 ν)) :
    ∀ᵐ p ∂ν.toMeasure, ∃ (m : ℕ → ℕ) (x : ∀ n, Input (m n)), Tendsto m atTop atTop ∧
      Tendsto (fun n => pair (m n) (x n)) atTop (𝓝 p) := by
  have h (k : ℕ) : ∀ᵐ p ∂ν.toMeasure, p ∈ closure (tailSet k) := by
    let B := (closure (tailSet k))ᶜ
    have hB : IsOpen B := isClosed_closure.isOpen_compl
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hB
    have he : (fun i => (law (ψ i) : Measure Joint) B) =ᶠ[atTop] fun _ => 0 :=
      (hψ.eventually (eventually_ge_atTop k)).mono fun n hn => outside_null _ _ hn
    rw [liminf_congr he, liminf_const] at h
    exact ae_iff.mpr (le_antisymm h bot_le)
  filter_upwards [ae_all_iff.mpr h] with p hp
  have h' (n : ℕ) : ∃ (m : ℕ) (x : Input m),
      n ≤ m ∧ dist (pair m x) p < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨m, hm, x, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hp n) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨m, x, hm, (dist_comm _ _).trans_lt hd⟩
  choose m x hm hx using h'
  refine ⟨m, x, tendsto_atTop_mono hm tendsto_id, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

private theorem exists_joint_subseq {f : ℕ → ProbabilityMeasure Joint}
    {α : ProbabilityMeasure Observation} {β : ProbabilityMeasure Observation}
    (hα : Tendsto (fun n => (f n).map Prod.fst) atTop (𝓝 α))
    (hβ : Tendsto (fun n => (f n).map Prod.snd) atTop (𝓝 β)) :
    ∃ (k : ℕ → ℕ) (ν : ProbabilityMeasure Joint), StrictMono k ∧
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

theorem exists_coupling {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∃ (ψ : ℕ → ℕ) (ν : ProbabilityMeasure Joint), Tendsto ψ atTop atTop ∧
      Tendsto (fun n => law (ψ n)) atTop (𝓝 ν) ∧
      ν.map Prod.fst = μ.prod unitTimeLaw ∧ ν.map Prod.snd = μ.prod unitTimeLaw := by
  have h (f : Joint → Observation) (he : ∀ n, (law n).map f =
      (planeTripleLaw n).prod (rankTimeLaw (n + 2))) :
      Tendsto (fun n => (law (φ n)).map f) atTop (𝓝 (μ.prod unitTimeLaw)) := by
    simp_rw [he]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hμ.prodMk_nhds (rankTimeLaw_limit.comp ((tendsto_add_atTop_nat 2).comp hφ)))
  obtain ⟨k, ν, hk, hν, hA, hB⟩ := exists_joint_subseq (f := law ∘ φ)
    (h _ law_fst) (h _ law_snd)
  exact ⟨φ ∘ k, ν, hφ.comp hk.tendsto_atTop, hν, hA, hB⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
