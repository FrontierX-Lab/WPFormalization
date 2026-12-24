import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.SignedCenteredEndpointTrace

/-! Finite disjoint actual quotient pieces have their full mass sum bounded
by the same canonical-area integral. No cardinality factor appears. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem finite_domain_injective_mass_sum_le {I : Type*}
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hc : IsClosed C) (base : C)
    (s : Finset I) (S : I → Set ℍ)
    (hm : ∀ i ∈ s, MeasurableSet (S i)) (hsub : ∀ i ∈ s, S i ⊆ C)
    (hi : ∀ i ∈ s, InjOn (OrbitSurface.projection Gamma) (S i))
    (hd : (↑s : Set I).PairwiseDisjoint (fun i => OrbitSurface.projection Gamma '' S i))
    (f : Space Gamma C → ℝ≥0∞) (hf : AEMeasurable f (canonicalArea Gamma C)) :
    (∑ i ∈ s, ∫⁻ x in S i, f (projection Gamma C base x)) ≤
      ∫⁻ q, f q ∂canonicalArea Gamma C := by
  let U := ⋃ i ∈ s, S i
  have hU : MeasurableSet U := s.measurableSet_biUnion hm
  have hUC : U ⊆ C := by
    intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨his, hx⟩ := mem_iUnion.mp hx
    exact hsub i his hx
  have hinj : InjOn (OrbitSurface.projection Gamma) U := by
    intro x hx y hy he
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    obtain ⟨his, hx⟩ := mem_iUnion.mp hx
    obtain ⟨j, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hjs, hy⟩ := mem_iUnion.mp hy
    by_cases hij : i = j
    · subst j
      exact hi i his hx hy he
    · exact (disjoint_left.mp (hd his hjs hij) ⟨x, hx, rfl⟩ ⟨y, hy, he.symm⟩).elim
  have hdisj : (↑s : Set I).PairwiseDisjoint S := by
    intro i his j hjs hij
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp (hd his hjs hij) ⟨x, hxi, rfl⟩ ⟨x, hxj, rfl⟩
  have hsum : (∫⁻ x in U, f (projection Gamma C base x)) =
      ∑ i ∈ s, ∫⁻ x in S i, f (projection Gamma C base x) :=
    lintegral_biUnion_finset hdisj hm _
  rw [← hsum]
  have hmp := actual_domain_projection_injective_piece Gamma C hInv hc base hU hUC hinj
  have he : (∫⁻ x in U, f (projection Gamma C base x)) =
      ∫⁻ q, f q ∂(canonicalArea Gamma C).restrict (projection Gamma C base '' U) := by
    rw [← hmp.map_eq]
    apply (lintegral_map' _ hmp.measurable.aemeasurable).symm
    rw [hmp.map_eq]
    exact hf.mono_measure Measure.restrict_le_self
  exact he.trans_le (lintegral_mono' Measure.restrict_le_self le_rfl)

end WP.V5.Stage1.FermiCollar
