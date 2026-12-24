import Papers.WP.Proof.Spectral.CriticalMatching.Complement.PartGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving.PartialSpectral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) [CompleteSpace V]
variable (hp : ∀ x : A.domain, V.starProjection x ∈ A.domain)
variable (hc : ∀ x : A.domain, A ⟨V.starProjection x,hp x⟩ = V.starProjection (A x))
include hp hc

omit [CompleteSpace H] in
theorem reducing_projected_graph (a b : H) (hab : (a,b) ∈ A.graph) :
    (V.orthogonalProjectionOnto a,V.orthogonalProjectionOnto b) ∈ (part A V).graph := by
  apply (part_graph_iff A V _ _).mpr
  obtain ⟨x,hx,hAx⟩ := (LinearPMap.mem_graph_iff A).mp hab
  have hx' : (x : H) = a := hx
  have hAx' : A x = b := hAx
  have hpa : V.starProjection a ∈ A.domain := hx' ▸ hp x
  apply (LinearPMap.mem_graph_iff A).mpr
  refine ⟨⟨V.starProjection a,hpa⟩,rfl,?_⟩
  have he : (⟨V.starProjection a,hpa⟩ : A.domain) = ⟨V.starProjection x,hp x⟩ :=
    Subtype.ext (congrArg V.starProjection hx').symm
  rw [he,hc x,hAx']
  rfl

omit [CompleteSpace H] in
theorem reducing_part_dense_domain (hd : Dense (A.domain : Set H)) :
    Dense ((part A V).domain : Set V) := by
  have hs : Function.Surjective V.orthogonalProjectionOnto := fun x =>
    ⟨x,V.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  refine hs.denseRange.dense_of_mapsTo V.orthogonalProjectionOnto.continuous hd ?_
  intro x hx
  apply (part_domain_iff A V _).mpr
  refine ⟨hp ⟨x,hx⟩,?_⟩
  change A ⟨V.starProjection x,hp ⟨x,hx⟩⟩ ∈ V
  rw [hc ⟨x,hx⟩]
  exact V.starProjection_apply_mem _

/-- A genuine reducing-space theorem for the literal partial operator. Both
projection-domain preservation and commutation are ordinary operator premises,
and are subsequently proved for the actual positive-window complement. -/
theorem reducing_part_selfAdjoint (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (part A V) := by
  have hd := reducing_part_dense_domain A V hp hc hA.dense_domain
  have hAg : A.graph.adjoint = A.graph := by
    rw [←LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hA]
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
  ext p
  constructor
  · intro h
    apply (part_graph_iff A V p.1 p.2).mpr
    rw [←hAg,Submodule.mem_adjoint_iff]
    intro a b hab
    have hh := (Submodule.mem_adjoint_iff _ _).mp h
      (V.orthogonalProjectionOnto a) (V.orthogonalProjectionOnto b)
      (reducing_projected_graph A V hp hc a b hab)
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using hh
  · intro h
    apply (Submodule.mem_adjoint_iff _ _).mpr
    intro a b hab
    have hfull := (part_graph_iff A V p.1 p.2).mp h
    rw [←hAg,Submodule.mem_adjoint_iff] at hfull
    exact hfull a b ((part_graph_iff A V a b).mp hab)

end WP.V5.Stage1.CriticalComplement
