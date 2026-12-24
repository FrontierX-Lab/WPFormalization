import Papers.WP.Proof.Geometry.ActualCorePI1.Equivalence

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C)

/-- The literal actual core quotient inclusion into its SAME complete
subgroup quotient, independent of finite-area or boundary metadata. -/
def orbitInclusion : C(Space Γ C, OrbitSurface Γ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Actual core projected paths commute with the SAME complete quotient
projection on all parameters, so their based homotopy classes commute. -/
theorem map_projectedLoopClass {x : C} (g : Γ)
    (p : Path x (translate Γ C hi g x)) :
    FundamentalGroup.map (orbitInclusion Γ C) (restrictedProjection Γ C x)
      (projectedLoopClass Γ C hi g p) =
        Loops.projectedLoopClass Γ g (p.map continuous_subtype_val) := by
  change Path.Homotopic.Quotient.mk
    ((projectedLoop Γ C hi g p).map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk (Loops.projectedLoop Γ g (p.map continuous_subtype_val))
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

/-- The two ACTUAL based-loop/deck correspondences commute with the
literal inclusion. A genuine path in the convex domain supplies every
deck endpoint; no target-surjectivity or group-identification field occurs. -/
theorem fundamentalGroupEquiv_natural (hconv : GeodesicallyConvex C) (x : C)
    (a : FundamentalGroup (Space Γ C) (restrictedProjection Γ C x)) :
    Loops.fundamentalGroupEquiv Γ x.val
      (FundamentalGroup.map (orbitInclusion Γ C) (restrictedProjection Γ C x) a) =
        fundamentalGroupEquiv Γ C hi hconv x a := by
  let := domain_simplyConnected C hconv ⟨x.val, x.property⟩
  let g := (fundamentalGroupEquiv Γ C hi hconv x a).unop
  let p : Path x (translate Γ C hi g x) := PathConnectedSpace.somePath x (translate Γ C hi g x)
  have hpa : projectedLoopClass Γ C hi g p = a := by
    apply (fundamentalGroupEquiv Γ C hi hconv x).injective
    rw [fundamentalGroupEquiv_projectedLoop]
    exact MulOpposite.op_unop _
  calc
    _ = Loops.fundamentalGroupEquiv Γ x.val
        (FundamentalGroup.map (orbitInclusion Γ C) (restrictedProjection Γ C x)
          (projectedLoopClass Γ C hi g p)) :=
      congrArg (fun b => Loops.fundamentalGroupEquiv Γ x.val
        (FundamentalGroup.map (orbitInclusion Γ C) (restrictedProjection Γ C x) b)) hpa.symm
    _ = MulOpposite.op g := by rw [map_projectedLoopClass, Loops.fundamentalGroupEquiv_projectedLoop]
    _ = _ := MulOpposite.op_unop _

include hi in
/-- The original actual core inclusion induces a bijection on π₁.
This is proved for the SAME literal quotient map, not an arbitrary
abstract isomorphism between two groups with matching scalar ranks. -/
theorem orbitInclusion_pi1_bijective (hconv : GeodesicallyConvex C) (x : C) :
    Function.Bijective (FundamentalGroup.map (orbitInclusion Γ C) (restrictedProjection Γ C x)) := by
  constructor
  · intro a b hab
    apply (fundamentalGroupEquiv Γ C hi hconv x).injective
    rw [← fundamentalGroupEquiv_natural Γ C hi hconv x a,
      ← fundamentalGroupEquiv_natural Γ C hi hconv x b, hab]
  · intro a
    refine ⟨(fundamentalGroupEquiv Γ C hi hconv x).symm (Loops.fundamentalGroupEquiv Γ x.val a), ?_⟩
    apply (Loops.fundamentalGroupEquiv Γ x.val).injective
    rw [fundamentalGroupEquiv_natural Γ C hi hconv x, MulEquiv.apply_symm_apply]

end WP.V5.Stage1.CorePI1
