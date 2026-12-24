import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBranchTrace

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
namespace PeriodicChart
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
variable (P : PeriodicChart X Z)

theorem trace_expand (y : Z) (s : P.Sections y)
    {M : Type} [AddCommMonoid M] (v : X → M)
    (h : ∀ x ∈ P.indices y, ∀ᶠ z in 𝓝 y, v (P.tag (s.lift x z)) = v (s.lift x z) ∧
      (v (s.lift x z) ≠ 0 → P.tag (s.lift x z) ∈ P.indices z)) :
    ∀ᶠ z in 𝓝 y, P.trace v z = ∑ x ∈ P.indices y, v (s.lift x z) := by
  classical
  filter_upwards [P.sections_near y s, (eventually_all_finset _).mpr h] with z hz hv
  let j := fun x => P.tag (s.lift x z)
  have hsub : P.indices z ⊆ (P.indices y).image j := by
    intro a ha
    obtain ⟨x, hx, he⟩ := hz.2 ha
    exact Finset.mem_image.mpr ⟨x, hx, he⟩
  unfold trace
  rw [Finset.sum_subset hsub, Finset.sum_image hz.1]
  · exact Finset.sum_congr rfl fun x hx => (hv x hx).1
  intro a ha ha'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  rw [show v (j x) = _ from (hv x hx).1]
  exact not_ne_iff.mp fun hh => ha' ((hv x hx).2 hh)

end PeriodicChart

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
