import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar

/-! The two actual lifted edge charts can be related along the entire
edge by the single deck transformation matching one endpoint. -/

noncomputable section
set_option autoImplicit false

open Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- Any two continuously lifted parametrizations of the same entire
quotient path differ by one actual deck transformation. -/
theorem actual_projected_lifts_deck_congruent {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (f g : C(A, ℍ)) (a : A)
    (h : ∀ t, OrbitSurface.projection Γ (f t) = OrbitSurface.projection Γ (g t)) :
    ∃ γ : Γ, ∀ t, γ • f t = g t := by
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ (f a) (g a)).mp (h a)
  have hEq : OrbitSurface.projection Γ ∘ (fun t => γ • f t) =
      OrbitSurface.projection Γ ∘ g := by
    funext t
    exact ((OrbitSurface.projection_eq_iff Γ (f t) (γ • f t)).mpr ⟨γ,rfl⟩).symm.trans (h t)
  refine ⟨γ,?_⟩
  exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (f.continuous.const_smul γ) g.continuous hEq a hγ)

end WP.V5.Stage1.GeodesicNeighborhood
