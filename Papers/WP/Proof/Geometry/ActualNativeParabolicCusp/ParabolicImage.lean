import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.EndEmbedding
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open CyclicMetric

/-- A real nested subregion's component stabilizer embeds in the larger
one at the SAME original base point. No cyclicity, area or inclusion-map
surjectivity assumption is required. -/
theorem component_stabilizer_mono (Γ : Subgroup SL(2,ℝ))
    (U V : Set (OrbitSurface Γ)) (hUV : U ⊆ V) (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∈ U) :
    MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) ≤
      MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' V) x) := by
  intro g hg
  have hcomp : connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x ⊆
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' V) x := connectedComponentIn_mono x (preimage_mono hUV)
  have hxU : x ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x := mem_connectedComponentIn hx
  have hgx : g • x ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x :=
    (show (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x = _ from hg).subset
      ⟨x,hxU,rfl⟩
  exact mem_component_stabilizer_of_point Γ V x g x (hcomp hxU) (hcomp hgx)

/-- Cyclicity of the whole actual face plus a primitive parabolic from
its true end forces equality with that original primitive power group.
This does not assume the end inclusion surjects on pi1. -/
theorem cyclic_subgroup_containing_primitive_parabolic_eq_zpowers
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (H : Subgroup Γ) [IsCyclic H] (δ : Γ) (hδH : δ ∈ H) (hδne : δ ≠ 1)
    (htr : |Matrix.trace (δ : SL(2,ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ δ) : H = Subgroup.zpowers δ := by
  let : CommGroup H := IsCyclic.commGroup
  apply le_antisymm
  · intro η hη
    have hcH : Commute (⟨η,hη⟩ : H) ⟨δ,hδH⟩ := Commute.all _ _
    have hc : Commute η δ := by
      change η*δ=δ*η
      exact congrArg Subtype.val hcH.eq
    obtain ⟨n,hn⟩ := (primitive_parabolic_centralizer Γ δ hδne htr hprim η).mp hc
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,hn.symm⟩
  · exact Subgroup.zpowers_le.mpr hδH

end WP.V5.Stage1.NativeCusp
