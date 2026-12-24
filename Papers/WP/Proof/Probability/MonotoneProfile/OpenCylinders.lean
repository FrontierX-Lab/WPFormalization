import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Bases

noncomputable section
namespace WP.Probability.MonotoneProfile
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Open finite-coordinate events, retaining their actual real-valued coordinates. -/
def IsOpenCylinder {E I : Type*} (q : E → I → ℝ) (C : Set E) : Prop :=
  ∃ (d : ℕ) (t : Fin d → I) (A : Set (Fin d → ℝ)),
    IsOpen A ∧ C = (fun f i => q f (t i)) ⁻¹' A

theorem IsOpenCylinder.isOpen {E I : Type*} [TopologicalSpace E]
    {q : E → I → ℝ} (hq : ∀ t, Continuous (fun f => q f t))
    {C : Set E} (hC : IsOpenCylinder q C) : IsOpen C := by
  obtain ⟨d, t, A, hA, rfl⟩ := hC
  exact hA.preimage (continuous_pi (fun i => hq (t i)))

theorem isOpenCylinder_empty {E I : Type*} (q : E → I → ℝ) :
    IsOpenCylinder q ∅ := by
  refine ⟨0, Fin.elim0, ∅, isOpen_empty, ?_⟩
  simp

theorem IsOpenCylinder.union {E I : Type*} {q : E → I → ℝ} {C D : Set E}
    (hC : IsOpenCylinder q C) (hD : IsOpenCylinder q D) :
    IsOpenCylinder q (C ∪ D) := by
  obtain ⟨d, t, A, hA, rfl⟩ := hC
  obtain ⟨e, s, B, hB, rfl⟩ := hD
  refine ⟨d + e, Fin.addCases t s,
    (fun z i => z (Fin.castAdd e i)) ⁻¹' A ∪
      (fun z i => z (Fin.natAdd d i)) ⁻¹' B,
    (hA.preimage (continuous_pi (fun i => continuous_apply _))).union
      (hB.preimage (continuous_pi (fun i => continuous_apply _))), ?_⟩
  ext f
  simp only [mem_union, mem_preimage, Fin.addCases_left, Fin.addCases_right]

theorem isOpenCylinder_finset_iUnion {E I J : Type*} {q : E → I → ℝ}
    (s : J → Set E) (F : Finset J) (h : ∀ j ∈ F, IsOpenCylinder q (s j)) :
    IsOpenCylinder q (⋃ j ∈ F, s j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using isOpenCylinder_empty q
  | @insert a F ha ih =>
    have hc := (h a (Finset.mem_insert_self a F)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.set_biUnion_insert] using hc

/-- An arbitrary open union has finite subunions approaching its probability mass.
The index set can be uncountable; only the state space is second countable. -/
theorem exists_finite_open_subunion_mass_gt
    {E I : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) (s : I → Set E) (hs : ∀ i, IsOpen (s i))
    (r : ℝ≥0∞) (hr : r < ν (⋃ i, s i)) :
    ∃ F : Finset I, r < ν (⋃ i ∈ F, s i) := by
  classical
  obtain ⟨T, hTcount, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable s hs
  have hTnonempty : T.Nonempty := by
    by_contra h
    have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [he] at hTU
    simp only [mem_empty_iff_false, iUnion_of_empty] at hTU
    have hz : ν (⋃ i, s i) = 0 := by rw [← hTU]; simp
    rw [hz] at hr
    exact (not_lt_of_ge bot_le) hr
  obtain ⟨f, hf⟩ := hTcount.exists_eq_range hTnonempty
  have hU : (⋃ i, s i) = ⋃ n, s (f n) := by
    rw [← hTU, hf]
    simp
  have ht : Tendsto (fun n => ν (accumulate (fun k => s (f k)) n)) atTop
      (𝓝 (ν (⋃ n, s (f n)))) := tendsto_measure_iUnion_accumulate
  rw [hU] at hr
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds hr)).exists
  refine ⟨(Finset.range (n + 1)).image f, ?_⟩
  simpa [accumulate_def] using hn

end WP.Probability.MonotoneProfile
