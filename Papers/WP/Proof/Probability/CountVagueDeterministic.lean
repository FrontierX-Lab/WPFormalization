import Math.Probability.FiniteMeasureTopology
import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.SupClosed

/-!
Deterministic reconstruction of genuine vague convergence from window counts.
All auxiliary topologies are the existing weak/vague topologies.
-/

noncomputable section
namespace WP.Probability

open MeasureTheory Filter Set TopologicalSpace
open scoped _root_.Topology ENNReal NNReal CompactlySupported

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem isPiSystem_of_infClosed {S : Set (Set E)} (hS : InfClosed S) :
    IsPiSystem S := fun _ hs _ ht _ => hS hs ht

omit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem supClosure_union_repr {S : Set (Set E)} {s : Set E}
    (hs : s ∈ supClosure S) :
    ∃ t : Finset (Set E), (∀ a ∈ t, a ∈ S) ∧ s = ⋃ a ∈ t, a := by
  obtain ⟨t, ht, hts, rfl⟩ := hs
  exact ⟨t, fun a ha => hts ha, by rw [Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion]; rfl⟩

/-- A finite-measure convergence criterion allowing finite unions of the
intersection-closed test family to form the neighborhood basis. -/
theorem finiteMeasure_tendsto_of_finiteUnion_basis
    [SecondCountableTopology E] [Nonempty E]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {S : Set (Set E)} (hS : InfClosed S) (hmeas : ∀ s ∈ S, MeasurableSet s)
    (hnb : ∀ U : Set E, IsOpen U → ∀ x ∈ U,
      ∃ s ∈ supClosure S, s ∈ 𝓝 x ∧ s ⊆ U)
    {μs : ι → FiniteMeasure E} {μ : FiniteMeasure E}
    (hmass : Tendsto (fun i => (μs i).mass) L (𝓝 μ.mass))
    (hvals : ∀ s ∈ S, Tendsto (fun i => μs i s) L (𝓝 (μ s))) :
    Tendsto μs L (𝓝 μ) := by
  let a : E := Classical.arbitrary E
  let νs : ι → FiniteMeasure E := fun i => μs i + finiteMeasureAnchor a
  let ν : FiniteMeasure E := μ + finiteMeasureAnchor a
  have hne (i : ι) : νs i ≠ 0 := finiteMeasure_add_anchor_ne_zero a (μs i)
  have hne' : ν ≠ 0 := finiteMeasure_add_anchor_ne_zero a μ
  have hmass' : Tendsto (fun i => (νs i).mass) L (𝓝 ν.mass) := by
    simpa only [νs, ν, FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply] using
      hmass.add_const ((finiteMeasureAnchor a).mass)
  have hnorm : ∀ s ∈ S, Tendsto (fun i => (νs i).normalize s) L (𝓝 (ν.normalize s)) := by
    intro s hs
    have heval : Tendsto (fun i => νs i s) L (𝓝 (ν s)) := by
      simpa only [νs, ν, FiniteMeasure.coeFn_add, Pi.add_apply] using
        (hvals s hs).add_const (finiteMeasureAnchor a s)
    simp_rw [fun i => (νs i).normalize_eq_of_nonzero (hne i) s,
      ν.normalize_eq_of_nonzero hne' s]
    exact (hmass'.inv₀ (ν.mass_nonzero_iff.mpr hne')).mul heval
  have hp : Tendsto (fun i => (νs i).normalize) L (𝓝 ν.normalize) := by
    apply (isPiSystem_of_infClosed hS.supClosure).tendsto_probabilityMeasure_of_tendsto_of_mem
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := supClosure_union_repr hs
      exact MeasurableSet.biUnion t.finite_toSet.countable (fun a ha => hmeas a (ht a ha))
    · exact hnb
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := supClosure_union_repr hs
      exact (isPiSystem_of_infClosed hS).tendsto_probabilityMeasure_biUnion ht hmeas hnorm
  exact (finiteMeasure_tendsto_add_iff (finiteMeasureAnchor a)).mp
    ((FiniteMeasure.tendsto_normalize_iff_tendsto hne').mp ⟨hp, hmass'⟩)

omit [BorelSpace E] in
theorem continuityWindowBasis_infClosed
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) :
    InfClosed (RelCompactBorelWindow.carrier '' R) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  obtain ⟨C, hC, hAB⟩ := hR.intersection A hA B hB
  exact ⟨C, hC, hAB⟩

omit [BorelSpace E] in
theorem continuityWindowBasis_finiteUnion_nhds
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) :
    ∀ U : Set E, IsOpen U → ∀ x ∈ U,
      ∃ s ∈ supClosure (RelCompactBorelWindow.carrier '' R), s ∈ 𝓝 x ∧ s ⊆ U := by
  intro U hU x hx
  obtain ⟨F, hFR, hK, hFU⟩ := hR.localApproximation {x} U isCompact_singleton hU
    (singleton_subset_iff.mpr hx)
  have hxF := interior_subset (hK (mem_singleton x))
  simp only [Set.mem_iUnion] at hxF
  obtain ⟨B, hBF, _⟩ := hxF
  have hF : F.Nonempty := ⟨B, hBF⟩
  refine ⟨⋃ B ∈ F, B.carrier, ?_, mem_interior_iff_mem_nhds.mp (hK rfl), hFU⟩
  have h := finsetSup'_mem_supClosure hF
    (fun B hBF => show B.carrier ∈ RelCompactBorelWindow.carrier '' R from
      ⟨B, hFR B hBF, rfl⟩)
  simpa only [Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion] using h

omit [BorelSpace E] in
theorem pointMeasure_finiteUnion_measure_lt_top
    (ξ : PointMeasure E) {R : Set (RelCompactBorelWindow E)} {D : Set E}
    (hD : D ∈ supClosure (RelCompactBorelWindow.carrier '' R)) : ξ.toMeasure D < ∞ := by
  obtain ⟨t, ht, rfl⟩ := supClosure_union_repr hD
  apply measure_biUnion_lt_top t.finite_toSet
  intro s hs
  obtain ⟨B, _, rfl⟩ := ht s hs
  exact window_measure_lt_top E ξ.toMeasure B

omit [BorelSpace E] in
theorem pointMeasure_tendsto_measureReal_finiteUnion
    {ι : Type*} {L : Filter ι} {ξs : ι → PointMeasure E} {ξ : PointMeasure E}
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, Tendsto (fun i => (ξs i).count E B) L (𝓝 (ξ.count E B)))
    {D : Set E} (hD : D ∈ supClosure (RelCompactBorelWindow.carrier '' R)) :
    Tendsto (fun i => (ξs i).toMeasure.real D) L (𝓝 (ξ.toMeasure.real D)) := by
  obtain ⟨t, ht, rfl⟩ := supClosure_union_repr hD
  refine (isPiSystem_of_infClosed (continuityWindowBasis_infClosed hR)).tendsto_measureReal_biUnion
    ht ?_ ?_ ?_ ?_
  · rintro s ⟨B, _, rfl⟩
    exact B.measurableSet
  · rintro s ⟨B, hB, rfl⟩
    have hc := (continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ))).continuousAt
      |>.tendsto.comp (hcounts B hB)
    simpa only [Measure.real, PointMeasure.count_spec, ENNReal.toReal_natCast,
      Function.comp_def] using hc
  · rintro s ⟨B, _, rfl⟩
    exact (window_measure_lt_top E ξ.toMeasure B).ne
  · rintro s ⟨B, _, rfl⟩ i
    exact (window_measure_lt_top E (ξs i).toMeasure B).ne

/-- Restriction to a finite union of basis windows is an actual finite measure. -/
def pointMeasureFiniteRestriction (ξ : PointMeasure E)
    {R : Set (RelCompactBorelWindow E)} {D : Set E}
    (hD : D ∈ supClosure (RelCompactBorelWindow.carrier '' R)) : FiniteMeasure E :=
  ⟨ξ.toMeasure.restrict D,
    isFiniteMeasure_restrict.mpr (pointMeasure_finiteUnion_measure_lt_top ξ hD).ne⟩

theorem pointMeasure_tendsto_finiteRestriction_of_counts
    [SecondCountableTopology E] [Nonempty E]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {ξs : ι → PointMeasure E} {ξ : PointMeasure E}
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, Tendsto (fun i => (ξs i).count E B) L (𝓝 (ξ.count E B)))
    {D : Set E} (hD : D ∈ supClosure (RelCompactBorelWindow.carrier '' R)) :
    Tendsto (fun i => pointMeasureFiniteRestriction (ξs i) hD) L
      (𝓝 (pointMeasureFiniteRestriction ξ hD)) := by
  apply finiteMeasure_tendsto_of_finiteUnion_basis (continuityWindowBasis_infClosed hR)
    (fun _ ⟨B, _, hB⟩ => hB ▸ B.measurableSet)
    (continuityWindowBasis_finiteUnion_nhds hR)
  · apply NNReal.tendsto_coe.mp
    simpa only [pointMeasureFiniteRestriction, FiniteMeasure.mass, FiniteMeasure.mk_apply,
      Measure.restrict_apply_univ, ENNReal.coe_toNNReal_eq_toReal, Measure.real] using
      pointMeasure_tendsto_measureReal_finiteUnion hR hcounts hD
  · intro s hs
    obtain ⟨B, hB, rfl⟩ := hs
    have hBD : B.carrier ∩ D ∈ supClosure (RelCompactBorelWindow.carrier '' R) :=
      (continuityWindowBasis_infClosed hR).supClosure
        (subset_supClosure ⟨B, hB, rfl⟩) hD
    apply NNReal.tendsto_coe.mp
    simpa only [pointMeasureFiniteRestriction, FiniteMeasure.mk_apply,
      Measure.restrict_apply B.measurableSet, ENNReal.coe_toNNReal_eq_toReal, Measure.real] using
      pointMeasure_tendsto_measureReal_finiteUnion hR hcounts hBD

/-- Convergence of all basis-window counts implies convergence in the original
compact-test vague topology. The intensity-continuity field is not needed by
this deterministic implication. In particular there is no boundary condition
on the limiting point measure and no nonempty-space hypothesis. -/
theorem pointMeasure_tendsto_of_basis_counts
    [SecondCountableTopology E]
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {ξs : ι → PointMeasure E} {ξ : PointMeasure E}
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, Tendsto (fun i => (ξs i).count E B) L (𝓝 (ξ.count E B))) :
    Tendsto ξs L (𝓝 ξ) := by
  classical
  let q := fun ξ : PointMeasure E => fun f : C_c(E, ℝ) => ∫ x, f x ∂ξ.toMeasure
  have hq : _root_.Topology.IsInducing q := ⟨rfl⟩
  apply hq.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro f
  change Tendsto (fun i => ∫ x, f x ∂(ξs i).toMeasure) L (𝓝 (∫ x, f x ∂ξ.toMeasure))
  by_cases hf : Function.support f = ∅
  · have hz : ∀ x, f x = 0 := by
      intro x
      by_contra hn
      have hx : x ∈ Function.support f := hn
      simp only [hf, Set.mem_empty_iff_false] at hx
    simpa only [hz, integral_zero] using (tendsto_const_nhds (x := (0 : ℝ)) (f := L))
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hf
  let : Nonempty E := ⟨x⟩
  obtain ⟨F, hFR, hK, _⟩ := hR.localApproximation (tsupport f) univ
    f.hasCompactSupport isOpen_univ (subset_univ _)
  let D : Set E := ⋃ B ∈ F, B.carrier
  have hfD : Function.support f ⊆ D :=
    (subset_tsupport f).trans (hK.trans interior_subset)
  have hxF := hfD hx
  simp only [D, Set.mem_iUnion] at hxF
  obtain ⟨B, hBF, _⟩ := hxF
  have hF : F.Nonempty := ⟨B, hBF⟩
  have hD : D ∈ supClosure (RelCompactBorelWindow.carrier '' R) := by
    have h := finsetSup'_mem_supClosure hF
      (fun B hBF => show B.carrier ∈ RelCompactBorelWindow.carrier '' R from
        ⟨B, hFR B hBF, rfl⟩)
    simpa only [D, Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion] using h
  have heq (η : PointMeasure E) : (∫ x in D, f x ∂η.toMeasure) = ∫ x, f x ∂η.toMeasure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra hn
    exact hy (hfD hn)
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (pointMeasure_tendsto_finiteRestriction_of_counts hR hcounts hD)
    f.toBoundedContinuousFunction
  simpa only [pointMeasureFiniteRestriction, FiniteMeasure.toMeasure_mk,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, heq] using h

/-- Continuous window counts give a continuous map into the genuine vague
space from any first-countable domain. -/
theorem pointMeasure_continuous_of_basis_counts
    [SecondCountableTopology E]
    {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {ν : Measure E} {R : Set (RelCompactBorelWindow E)}
    (hR : ContinuityWindowBasis E ν R) (Ξ : A → PointMeasure E)
    (hcounts : ∀ B ∈ R, Continuous (fun a => (Ξ a).count E B)) :
    Continuous Ξ := by
  apply continuous_iff_continuousAt.mpr
  intro a
  exact pointMeasure_tendsto_of_basis_counts hR
    (fun B hB => (hcounts B hB).continuousAt)

end WP.Probability
