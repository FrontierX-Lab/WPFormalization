import Papers.WP.Proof.Spectral.V5UnboundedSpectrum

/-! The symmetric closed graph identifies the pairing of two cutoff wave
remainders with the difference of their two physical forcing pairings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Green's identity for two inhomogeneous waves of the same actual
self-adjoint partial operator, with the original complex signs. -/
theorem cutoff_graph_green_pair
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A : V→ₗ.[ℂ]V) (hA : IsSelfAdjoint A)
    (s t : ℂ) (u v F G : V)
    (hu : (u,s • u-F)∈A.graph) (hv : (v,t • v-G)∈A.graph) :
    (s-conj t)*⟪v,u⟫_ℂ = ⟪v,F⟫_ℂ-⟪G,u⟫_ℂ := by
  obtain ⟨u₀,hu₀,hU⟩ := (LinearPMap.mem_graph_iff A).mp hu
  obtain ⟨v₀,hv₀,hV⟩ := (LinearPMap.mem_graph_iff A).mp hv
  have hSym := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hSym
  have h := hSym v₀ u₀
  change ⟪A v₀,(u₀:V)⟫_ℂ=⟪(v₀:V),A u₀⟫_ℂ at h
  change (u₀:V)=u at hu₀
  change (v₀:V)=v at hv₀
  change A u₀=s • u-F at hU
  change A v₀=t • v-G at hV
  rw [hu₀,hv₀,hU,hV,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right] at h
  linear_combination -h

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
