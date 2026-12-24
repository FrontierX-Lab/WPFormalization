import Papers.WP.Proof.Probability.V5RadonVague
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Metrizable.Urysohn

/-! Finite atomic measures are vaguely dense among locally finite positive Radon measures. -/

noncomputable section
namespace WP.Probability.LocallyFiniteRadonMeasure
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal CompactlySupported Topology

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

private def ofFinite (μ : Measure E) [IsFiniteMeasure μ] : LocallyFiniteRadonMeasure E :=
  ⟨μ, inferInstance, inferInstance⟩

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
private theorem tendsto_vague {ι : Type*} {l : Filter ι} {u : ι → LocallyFiniteRadonMeasure E}
    {μ : LocallyFiniteRadonMeasure E}
    (h : ∀ φ : C_c(E, ℝ), Tendsto (fun i => ∫ x, φ x ∂(u i).toMeasure) l
      (𝓝 (∫ x, φ x ∂μ.toMeasure))) : Tendsto u l (𝓝 μ) := by
  change Tendsto u l (@nhds _ (TopologicalSpace.induced
    (fun ρ : LocallyFiniteRadonMeasure E => fun φ : C_c(E, ℝ) => ∫ x, φ x ∂ρ.toMeasure)
    inferInstance) μ)
  rw [nhds_induced, Filter.tendsto_comap_iff]
  exact tendsto_pi_nhds.mpr h

private def atomicMeasure (n : ℕ) (p : Fin n → ℝ≥0 × E) : LocallyFiniteRadonMeasure E :=
  ofFinite E (∑ i, (p i).1 • Measure.dirac (p i).2)

private theorem continuous_atomicMeasure (n : ℕ) :
    Continuous (atomicMeasure E n) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro φ
  have h (p : Fin n → ℝ≥0 × E) :
      (∫ x, φ x ∂(atomicMeasure E n p).toMeasure) =
        ∑ i, ((p i).1 : ℝ) * φ (p i).2 := by
    change (∫ x, φ x ∂(∑ i, (p i).1 • Measure.dirac (p i).2)) = _
    rw [integral_finsetSum_measure (fun i _ => φ.integrable)]
    simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  simp only [Function.comp_def, h]
  exact continuous_finsetSum _ fun i _ =>
    (NNReal.continuous_coe.comp (continuous_apply i).fst).mul
      (φ.continuous.comp (continuous_apply i).snd)

omit [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] in
private theorem eq_of_toMeasure_eq {μ ν : LocallyFiniteRadonMeasure E}
    (h : μ.toMeasure = ν.toMeasure) : μ = ν := by
  cases μ
  cases ν
  cases h
  rfl

private theorem simple_map_mem_atomic (μ : Measure E) [IsFiniteMeasure μ] (f : SimpleFunc E E) :
    ∃ n p, atomicMeasure E n p = ofFinite E (μ.map f) := by
  classical
  let : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  let e := Fintype.equivFin f.range
  refine ⟨Fintype.card f.range, fun i =>
    ( (μ (f ⁻¹' {((e.symm i : f.range) : E)})).toNNReal, (e.symm i : f.range)), ?_⟩
  apply eq_of_toMeasure_eq E
  have hm := (Measure.ae_mem_finset_iff_map_eq_sum_dirac (μ := μ) (s := f.range) f.measurable.aemeasurable).mp
    (Eventually.of_forall f.mem_range_self)
  change (∑ i, (μ (f ⁻¹' {((e.symm i : f.range) : E)})).toNNReal •
    Measure.dirac ((e.symm i : f.range) : E)) = μ.map f
  rw [hm, ← Finset.sum_coe_sort f.range]
  refine Fintype.sum_equiv e.symm _ _ fun i => ?_
  ext S hS
  simp only [Measure.nnreal_smul_coe_apply, Measure.smul_apply, ENNReal.coe_toNNReal (measure_ne_top μ _), smul_eq_mul]

theorem vague_separableSpace : SeparableSpace (LocallyFiniteRadonMeasure E) := by
  classical
  let A := ⋃ n : ℕ, range (atomicMeasure E n)
  have hDense : Dense A := by
    intro μ
    cases isEmpty_or_nonempty E with
    | inl hEmpty =>
      let := hEmpty
      apply subset_closure
      refine mem_iUnion.mpr ⟨0, ?_⟩
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      exact eq_of_toMeasure_eq E
        ((Measure.eq_zero_of_isEmpty _).trans (Measure.eq_zero_of_isEmpty _).symm)
    | inr hNonempty =>
      let := hNonempty
      let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
      let x₀ := Classical.choice hNonempty
      let f := SimpleFunc.approxOn (fun x : E => x) measurable_id univ x₀ (mem_univ _)
      let K := CompactExhaustion.choice E
      have hRestrict (n : ℕ) : IsFiniteMeasure (μ.toMeasure.restrict (K n)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (K.isCompact n).measure_lt_top⟩
      let ν (n : ℕ) := @ofFinite E _ _ _ _ _ _ (μ.toMeasure.restrict (K n)) (hRestrict n)
      have hν (n : ℕ) : ν n ∈ closure A := by
        let ρ := (ν n).toMeasure
        let : IsFiniteMeasure ρ := hRestrict n
        let v (i : ℕ) := @ofFinite E _ _ _ _ _ _ (ρ.map (f i)) (ρ.isFiniteMeasure_map (f i))
        have hV (i : ℕ) : v i ∈ A := by
          obtain ⟨k,p,he⟩ := simple_map_mem_atomic E ρ (f i)
          exact mem_iUnion.mpr ⟨k, ⟨p, he⟩⟩
        have hLim : Tendsto v atTop (𝓝 (ν n)) := by
          apply tendsto_vague E
          intro φ
          have hEq (i : ℕ) :
              (∫ x, φ x ∂(v i).toMeasure) = ∫ x, φ (f i x) ∂ρ :=
            integral_map (f i).measurable.aemeasurable φ.continuous.aestronglyMeasurable
          simp only [hEq]
          apply tendsto_integral_of_dominated_convergence
            (fun _ : E => ‖φ.toBoundedContinuousFunction‖)
          · exact fun i => (φ.continuous.measurable.comp (f i).measurable).aestronglyMeasurable
          · exact integrable_const _
          · exact fun i => Eventually.of_forall fun x =>
              φ.toBoundedContinuousFunction.norm_coe_le_norm (f i x)
          · exact Eventually.of_forall fun x =>
              (φ.continuous.tendsto x).comp
                (SimpleFunc.tendsto_approxOn measurable_id (mem_univ x₀)
                  (show x ∈ closure (univ : Set E) by simp))
        exact isClosed_closure.mem_of_tendsto hLim (Eventually.of_forall fun i => subset_closure (hV i))
      refine isClosed_closure.mem_of_tendsto (f := ν) (b := atTop) ?_ (Eventually.of_forall hν)
      apply tendsto_vague E
      intro φ
      apply tendsto_const_nhds.congr'
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact φ.hasCompactSupport
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        Function.notMem_support.mp (fun hs => hx
          (K.subset hm (hn (subset_closure hs))))).symm
  choose d hd hdense using fun n : ℕ => exists_countable_dense (Fin n → ℝ≥0 × E)
  let D := ⋃ n, atomicMeasure E n '' d n
  refine ⟨D, countable_iUnion (fun n => (hd n).image _), ?_⟩
  have hAD : A ⊆ closure D := by
    intro ρ hρ
    obtain ⟨n,p,rfl⟩ := mem_iUnion.mp hρ
    exact closure_mono (subset_iUnion (fun k => atomicMeasure E k '' d k) n)
      (mem_closure_image (continuous_atomicMeasure E n).continuousAt (hdense n p))
  exact fun μ => closure_minimal hAD isClosed_closure (hDense μ)

end WP.Probability.LocallyFiniteRadonMeasure
