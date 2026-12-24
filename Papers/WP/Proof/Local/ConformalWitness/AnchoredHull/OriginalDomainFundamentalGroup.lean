import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainFiniteGeneration
import Papers.WP.Proof.Geometry.HyperbolicLoops

/-! In (X.5) the compact original domain in its monodromy cover
carries the entire deck group of that cover. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (Ω : Set (OrbitSurface Γ)) (x : ℍ)

local notation "C" => connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Ω) x
local notation "H" => componentGroup Γ Ω x
local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ Ω x)
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ Ω x)
local notation "πH" => OrbitSurface.projection H
local notation "U" => πH '' C

/-- Every based class of the actual monodromy cover is carried by the
compact lift of the original domain. Its representative loop can
be chosen inside the original open lift, before any filling. -/
theorem actual_original_domain_closure_inclusion_pi1_surjective
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection Γ x ∈ Ω) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(closure U, OrbitSurface H))
      (⟨πH x, subset_closure (mem_image_of_mem πH (mem_connectedComponentIn hx))⟩ : closure U)) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hC : IsOpen C :=
    (hΩ.preimage (OrbitSurface.continuous_projection Γ)).connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hConn : IsPathConnected C :=
    hC.isConnected_iff_isPathConnected.mp ⟨⟨x, hxC⟩, isPreconnected_connectedComponentIn⟩
  let b : closure U := ⟨πH x, subset_closure (mem_image_of_mem πH hxC)⟩
  let i : C(closure U, OrbitSurface H) := ⟨Subtype.val, continuous_subtype_val⟩
  change Function.Surjective (FundamentalGroup.map i b)
  intro a
  let g : H := (Loops.fundamentalGroupEquiv H x a).unop
  have hEnd : g • x ∈ C := componentGroup_invariant Γ Ω x g x hxC
  have hJoin := hConn.joinedIn x hxC (g • x) hEnd
  let F : Path x (g • x) := hJoin.somePath
  let q : Path b b := {
    toFun := fun t => ⟨πH (F t), subset_closure (mem_image_of_mem πH (hJoin.somePath_mem t))⟩
    continuous_toFun := ((OrbitSurface.continuous_projection H).comp F.continuous).subtype_mk _
    source' := Subtype.ext (congrArg πH F.source)
    target' := Subtype.ext ((congrArg πH F.target).trans (OrbitSurface.projection_smul H g x)) }
  refine ⟨FundamentalGroup.fromPath ⟦q⟧, ?_⟩
  apply (Loops.fundamentalGroupEquiv H x).injective
  have hPath : q.map i.continuous = Loops.projectedLoop H g F := by
    ext t
    rfl
  have hLoop : (FundamentalGroup.map i b) (FundamentalGroup.fromPath ⟦q⟧) =
      Loops.projectedLoopClass H g F := by
    change ⟦q.map i.continuous⟧ = ⟦Loops.projectedLoop H g F⟧
    rw [hPath]
  rw [hLoop, Loops.fundamentalGroupEquiv_projectedLoop]
  exact MulOpposite.op_unop _

end WP.V5.Local.ConformalWitness.AnchoredHull
