import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.Geometry.HyperbolicModel

variable (K Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hK : K ≤ Δ)

omit [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- The SAME actual subgroup orbit map sends each actual projected loop
to the original projected loop with the same matrix and upstairs path. -/
theorem subgroup_map_projectedLoopClass {z : ℍ} (g : K) (p : Path z (g • z)) :
    FundamentalGroup.map (SubgroupLoops.inclusion K Δ hK) (OrbitSurface.projection K z)
      (Loops.projectedLoopClass K g p) =
        Loops.projectedLoopClass Δ (Subgroup.inclusion hK g) p := by
  change Path.Homotopic.Quotient.mk
    ((Loops.projectedLoop K g p).map (SubgroupLoops.inclusion K Δ hK).continuous) =
      Path.Homotopic.Quotient.mk (Loops.projectedLoop Δ (Subgroup.inclusion hK g) p)
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

/-- Exact naturalness with the original included matrices, retaining the
opposite-group convention of the actual based-loop/deck equivalences. -/
theorem subgroup_fundamentalGroupEquiv_natural (z : ℍ)
    (a : FundamentalGroup (OrbitSurface K) (OrbitSurface.projection K z)) :
    (Loops.fundamentalGroupEquiv Δ z
      (FundamentalGroup.map (SubgroupLoops.inclusion K Δ hK) (OrbitSurface.projection K z) a)).unop =
        Subgroup.inclusion hK (Loops.fundamentalGroupEquiv K z a).unop := by
  let g := (Loops.fundamentalGroupEquiv K z a).unop
  let p : Path z (g • z) := PathConnectedSpace.somePath z (g • z)
  have hpa : Loops.projectedLoopClass K g p = a := by
    apply (Loops.fundamentalGroupEquiv K z).injective
    rw [Loops.fundamentalGroupEquiv_projectedLoop]
    exact MulOpposite.op_unop _
  calc
    _ = (Loops.fundamentalGroupEquiv Δ z
        (FundamentalGroup.map (SubgroupLoops.inclusion K Δ hK) (OrbitSurface.projection K z)
          (Loops.projectedLoopClass K g p))).unop :=
      congrArg (fun b => (Loops.fundamentalGroupEquiv Δ z
        (FundamentalGroup.map (SubgroupLoops.inclusion K Δ hK) (OrbitSurface.projection K z) b)).unop) hpa.symm
    _ = Subgroup.inclusion hK g := by
      rw [subgroup_map_projectedLoopClass, Loops.fundamentalGroupEquiv_projectedLoop]
      rfl
    _ = _ := rfl

/-- The literal actual subgroup quotient inclusion induces an injective
π₁ map, by its proved naturalness and matrix-subgroup injectivity. -/
theorem subgroup_inclusion_pi1_injective (z : ℍ) :
    Function.Injective (FundamentalGroup.map (SubgroupLoops.inclusion K Δ hK)
      (OrbitSurface.projection K z)) := by
  intro a b hab
  apply (Loops.fundamentalGroupEquiv K z).injective
  apply MulOpposite.unop_injective
  apply Subgroup.inclusion_injective hK
  rw [← subgroup_fundamentalGroupEquiv_natural K Δ hK z a,
    ← subgroup_fundamentalGroupEquiv_natural K Δ hK z b, hab]

end WP.V5.Stage1.CorePI1
