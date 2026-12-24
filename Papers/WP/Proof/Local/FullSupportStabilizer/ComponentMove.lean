import Papers.WP.Proof.Local.HullComponents.Plane
import Papers.WP.Proof.Local.ClusterHulls.HullTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FullSupportStabilizer
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Local.ClusterHulls

/-- Literal graph preimage invariance, with all repeated translating deck
indices retained. No simple/disjoint cut assumption is needed. -/
theorem nativeGraph_image (Delta : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Delta)) (g : Delta) :
    (fun z : ℍ => g • z) '' upstairsCut Delta F = upstairsCut Delta F := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (upstairsCut_invariant Delta F g w).mpr hw
  · intro hz
    exact ⟨g⁻¹ • z,(upstairsCut_invariant Delta F g⁻¹ z).mpr hz,smul_inv_smul g z⟩

/-- The actual deck transformation moves a genuine CONNECTED component to
the corresponding connected component of the same actual graph. -/
theorem nativeComponent_image (Delta : Subgroup SL(2,ℝ))
    (F : Finset (Classes.Primitive Delta)) (x : ℍ) (hx : x ∈ upstairsCut Delta F)
    (g : Delta) :
    (fun z : ℍ => g • z) '' connectedComponentIn (upstairsCut Delta F) x =
      connectedComponentIn (upstairsCut Delta F) (g • x) := by
  let e : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul (g : SL(2,ℝ))
  have he := e.toHomeomorph.image_connectedComponentIn hx
  change (fun z : ℍ => g • z) '' connectedComponentIn (upstairsCut Delta F) x =
    connectedComponentIn ((fun z : ℍ => g • z) '' upstairsCut Delta F) (g • x) at he
  rw [nativeGraph_image] at he
  exact he

end WP.V5.Local.FullSupportStabilizer
