import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Continuous
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Topology.PlanarFirstExit

/-- The first exit of a continuous real-parameter curve from an open set.
The entire half-open parameter interval stays in the open set, and its right
endpoint lands on the frontier. No local connectedness assumption is needed. -/
theorem exists_firstExit {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {γ : ℝ → X} (hγ : Continuous γ) {a T : ℝ}
    (haT : a ≤ T) (ha : γ a ∈ U) (hT : γ T ∉ U) :
    ∃ r ∈ Ioc a T, γ r ∈ frontier U ∧ ∀ t ∈ Ico a r, γ t ∈ U := by
  let S : Set ℝ := Ici a ∩ γ ⁻¹' Uᶜ
  have hSclosed : IsClosed S := isClosed_Ici.inter (hU.isClosed_compl.preimage hγ)
  have hSne : S.Nonempty := ⟨T, haT, hT⟩
  have hSb : BddBelow S := ⟨a, fun _ h => h.1⟩
  let r := sInf S
  have hr : r ∈ S := hSclosed.csInf_mem hSne hSb
  have har : a < r := by
    refine lt_of_le_of_ne hr.1 ?_
    intro he
    exact hr.2 (he ▸ ha)
  have hrT : r ≤ T := csInf_le hSb ⟨haT,hT⟩
  have hbefore : ∀ t ∈ Ico a r, γ t ∈ U := by
    intro t ht
    by_contra hn
    exact (not_le_of_gt ht.2) (csInf_le hSb ⟨ht.1,hn⟩)
  have hcl : γ r ∈ closure U := by
    have hrcl : r ∈ closure (Ico a r) := by
      rw [closure_Ico har.ne]
      exact ⟨har.le, le_rfl⟩
    apply closure_mono (Set.image_subset_iff.mpr hbefore)
    exact mem_closure_image hγ.continuousAt hrcl
  exact ⟨r, ⟨har, hrT⟩, ⟨hcl, fun hi => hr.2 (interior_subset hi)⟩, hbefore⟩

end WP.Topology.PlanarFirstExit
