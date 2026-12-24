import Papers.WP.Proof.Local.SamplingCounting.Multiplicity
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.ENat.SuccOrder

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

/-- Literal counting measure on the actual subgroup, in the ambient PSL
Borel space. Local finiteness is only claimed later on the discrete locus. -/
def subgroupCounting (Gamma : SubgroupState) : Measure PSL2 :=
  Measure.count.restrict (Gamma.group : Set PSL2)

theorem measurable_open_encard (U : Set PSL2) (hU : IsOpen U) :
    Measurable (fun Gamma : SubgroupState => ((Gamma.group : Set PSL2) ∩ U).encard) := by
  apply ENat.measurable_iff.mpr
  intro n
  have he : (fun Gamma : SubgroupState => ((Gamma.group : Set PSL2) ∩ U).encard) ⁻¹' {(n : ℕ∞)} =
      {Gamma : SubgroupState | (n : ℕ∞) ≤ ((Gamma.group : Set PSL2) ∩ U).encard} \
      {Gamma : SubgroupState | ((n+1 : ℕ) : ℕ∞) ≤ ((Gamma.group : Set PSL2) ∩ U).encard} := by
    ext Gamma
    simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, by exact_mod_cast Nat.not_succ_le_self n⟩
    · rintro ⟨hle, hnot⟩
      apply le_antisymm _ hle
      have hlt := lt_of_not_ge hnot
      exact ENat.lt_natCast_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hlt)
  rw [he]
  exact (isOpen_nat_le_open_count U hU n).measurableSet.diff
    (isOpen_nat_le_open_count U hU (n+1)).measurableSet

theorem subgroupCounting_apply (Gamma : SubgroupState) (s : Set PSL2) (hs : MeasurableSet s) :
    subgroupCounting Gamma s = (((Gamma.group : Set PSL2) ∩ s).encard : ℝ≥0∞) := by
  have hGamma : MeasurableSet (Gamma.group : Set PSL2) := Gamma.closedGroup.isClosed'.measurableSet
  rw [subgroupCounting, Measure.restrict_apply hs, Measure.count_apply (hs.inter hGamma)]
  rw [Set.inter_comm]

theorem measurable_subgroupCounting_open (U : Set PSL2) (hU : IsOpen U) :
    Measurable (fun Gamma : SubgroupState => subgroupCounting Gamma U) := by
  simp only [subgroupCounting_apply _ U hU.measurableSet]
  exact (measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp
    (measurable_open_encard U hU)

end WP.V5.Local.SamplingCounting
