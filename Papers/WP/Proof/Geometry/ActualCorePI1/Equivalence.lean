import Papers.WP.Proof.Geometry.ActualCorePI1.DomainCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C)

/-- The actual restricted matrix translate, with its invariant-domain proof. -/
def translate (g : Γ) (x : C) : C := ⟨g • x.val, hi g x.val x.property⟩

/-- Natural actual core based-loop/deck correspondence, with Mathlib's
opposite-group convention and the original matrix action retained. -/
def fundamentalGroupEquiv (hconv : GeodesicallyConvex C) (x : C) :
    FundamentalGroup (Space Γ C) (restrictedProjection Γ C x) ≃* Γᵐᵒᵖ := by
  letI := domainAction Γ C hi
  letI := domain_simplyConnected C hconv ⟨x.val, x.property⟩
  exact (restrictedProjection_quotientCovering Γ C hi).fundamentalGroupEquiv ⟨x, rfl⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem restrictedProjection_smul (g : Γ) (x : C) :
    restrictedProjection Γ C (translate Γ C hi g x) = restrictedProjection Γ C x := by
  apply Subtype.ext
  exact OrbitSurface.projection_smul Γ g x.val

/-- A genuine path in the ACTUAL convex core, from a point to its actual
matrix translate, projects to a based loop in that SAME core quotient. -/
def projectedLoop {x : C} (g : Γ) (p : Path x (translate Γ C hi g x)) :
    Path (restrictedProjection Γ C x) (restrictedProjection Γ C x) :=
  (p.map (continuous_restrictedProjection Γ C)).cast rfl (restrictedProjection_smul Γ C hi g x).symm

def projectedLoopClass {x : C} (g : Γ) (p : Path x (translate Γ C hi g x)) :
    FundamentalGroup (Space Γ C) (restrictedProjection Γ C x) :=
  .fromPath ⟦projectedLoop Γ C hi g p⟧

/-- Exact endpoint normalization for every genuine actual core path. -/
theorem fundamentalGroupEquiv_projectedLoop (hconv : GeodesicallyConvex C)
    {x : C} (g : Γ) (p : Path x (translate Γ C hi g x)) :
    fundamentalGroupEquiv Γ C hi hconv x (projectedLoopClass Γ C hi g p) = MulOpposite.op g := by
  let := domainAction Γ C hi
  let hp := restrictedProjection_quotientCovering Γ C hi
  change hp.fundamentalGroupToMulOpposite ⟨x, rfl⟩ (projectedLoopClass Γ C hi g p) = _
  apply hp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq
    (γ := (projectedLoopClass Γ C hi g p).toPath)
    (ex := ⟨x, rfl⟩) (ey := ⟨g • x, restrictedProjection_smul Γ C hi g x⟩) ⟦p⟧ (by rfl)
  exact (congrArg Subtype.val hm).symm

end WP.V5.Stage1.CorePI1
