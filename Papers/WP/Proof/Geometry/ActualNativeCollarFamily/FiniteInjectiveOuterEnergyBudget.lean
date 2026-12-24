import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.InteriorPieceEnergy

/-! A finite family of actual injective cells with disjoint quotient images
has its SUM of energies bounded by the SAME original fundamental-domain
energy. There is no cardinal factor or assumed sum-energy estimate. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem finite_injective_piece_energy_sum_le {I : Type*}
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (s : Finset I) (S : I → Set ℍ)
    (hm : ∀ i ∈ s, MeasurableSet (S i)) (hsub : ∀ i ∈ s, S i ⊆ interior C)
    (hi : ∀ i ∈ s, InjOn (OrbitSurface.projection Gamma) (S i))
    (hd : (↑s : Set I).PairwiseDisjoint (fun i => OrbitSurface.projection Gamma '' S i)) :
    (∑ i ∈ s, actualWeakPieceEnergy (S i) gx gy) ≤ domainGradientEnergy Gamma C gx gy := by
  let U := ⋃ i ∈ s, S i
  have hU : MeasurableSet U := s.measurableSet_biUnion hm
  have hUC : U ⊆ interior C := by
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
  have hsum : actualWeakPieceEnergy U gx gy = ∑ i ∈ s, actualWeakPieceEnergy (S i) gx gy :=
    lintegral_biUnion_finset hdisj hm _
  rw [← hsum]
  exact actual_interior_injective_piece_energy_le Gamma C hInv hI u gx gy hw U hU hUC hinj

end WP.V5.Stage1.FermiCollar
