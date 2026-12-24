import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction
import Mathlib.Topology.Compactness.Lindelof

/-! A regular spectral region and an actual countable exceptional set
give the scalar measure decomposition without a singular continuous part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Filter MeasureTheory Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.PartialSpectral

/-- The isolated finite multiplicity energies of a partial operator form
a countable subset of the actual real spectral line. -/
theorem countable_isolated_finite_multiplicity_energies
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : V→ₗ.[ℂ]V) :
    {x | IsIsolatedFiniteMultiplicityEigenvalue A x}.Countable := by
  let S := {x | IsIsolatedFiniteMultiplicityEigenvalue A x}
  have hSpec : S⊆realSpectrum A := by
    intro x hx
    obtain ⟨_,_,ε,_,hEq⟩ := hx
    have h : x∈realSpectrum A ∩ Ioo (x-ε) (x+ε) := by rw [hEq]; exact mem_singleton _
    exact h.1
  have hD : IsDiscrete S := isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => by
    obtain ⟨_,_,ε,hε,hEq⟩ := (show IsIsolatedFiniteMultiplicityEigenvalue A x from hx)
    refine ⟨Ioo (x-ε) (x+ε),isOpen_Ioo,?_⟩
    apply Subset.antisymm
    · intro y hy
      have hy' : y∈realSpectrum A ∩ Ioo (x-ε) (x+ε) := ⟨hSpec hy.2,hy.1⟩
      rwa [hEq] at hy'
    · rintro y (rfl : y=x)
      exact ⟨⟨by linarith,by linarith⟩,hx⟩
  exact (isLindelof_iff_lindelofSpace.mpr inferInstance : IsLindelof S).countable_of_isDiscrete hD

/-- Restricting a measure to a countable set gives its exact singleton
masses as a sum of literal Dirac measures. -/
theorem spectral_measure_restrict_countable_eq_sum
    (ν : Measure ℝ) (B : Set ℝ) (hB : B.Countable) :
    ν.restrict B = Measure.sum (fun x : B => ν {x.val} • Measure.dirac x.val) := by
  have : Countable B := hB.to_subtype
  ext D hD
  rw [Measure.restrict_apply hD,Measure.sum_apply _ hD]
  have hsum := tsum_measure_preimage_singleton (μ:=ν.restrict D) (f:=id) hB
    (fun x _ => measurableSet_singleton x)
  change (∑' b : B, (ν.restrict D) {b.val})=(ν.restrict D) B at hsum
  rw [Measure.restrict_apply hB.measurableSet] at hsum
  rw [inter_comm,←hsum]
  apply tsum_congr
  intro x
  rw [Measure.restrict_apply (measurableSet_singleton x.val),Measure.smul_apply,
    Measure.dirac_apply' _ hD]
  by_cases hx : x.val∈D
  · simp [hx,singleton_inter_of_mem hx]
  · simp [hx,singleton_inter_of_notMem hx]

/-- Disjoint regular and exceptional parts combine into all of the measure
as soon as their complement has zero scalar spectral mass. -/
theorem spectral_measure_decompose_on_countable_complement
    (ν : Measure ℝ) (U B : Set ℝ) (hU : MeasurableSet U) (hB : B.Countable)
    (hDisj : Disjoint U B) (hFull : ν (U∪B)ᶜ=0) :
    ν=ν.restrict U+Measure.sum (fun x : B => ν {x.val} • Measure.dirac x.val) := by
  rw [←spectral_measure_restrict_countable_eq_sum ν B hB,←Measure.restrict_union' hDisj hU]
  exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hFull)).symm

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
