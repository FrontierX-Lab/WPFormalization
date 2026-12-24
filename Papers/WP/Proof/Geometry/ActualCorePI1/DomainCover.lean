import Papers.WP.Proof.Geometry.ActualCorePI1.Topology

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- The literal restriction of the original matrix action to an invariant
actual domain; no abstract deck action is supplied. -/
@[instance_reducible] def domainAction (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C) : MulAction Γ C where
  smul g x := ⟨g • x.val, hi g x.val x.property⟩
  one_smul x := Subtype.ext (one_smul Γ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

/-- The SAME actual restricted orbit projection is a quotient covering
map for the SAME original matrix action, including actual boundary points. -/
theorem restrictedProjection_quotientCovering (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) :
    letI := domainAction Γ C hi
    IsQuotientCoveringMap (restrictedProjection Γ C) Γ := by
  let := domainAction Γ C hi
  refine {
    toIsQuotientMap := (restrictedProjection_openQuotient Γ C hi).isQuotientMap
    continuous_const_smul := ?_
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro g
    apply Continuous.subtype_mk
    exact (continuous_const_smul g).comp continuous_subtype_val
  · intro x y
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro he
      obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ x.val y.val).mp
        (congrArg Subtype.val he)
      refine ⟨g⁻¹, Subtype.ext ?_⟩
      change g⁻¹ • y.val = x.val
      rw [← hg, inv_smul_smul]
    · rintro ⟨g, hg⟩
      apply Subtype.ext
      change OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val
      have hv : g • y.val = x.val := congrArg Subtype.val hg
      rw [← hv, OrbitSurface.projection_smul]
  · intro x
    obtain ⟨U, hU, hdis⟩ := (Loops.projection_isQuotientCoveringMap Γ).disjoint x.val
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    intro g hg
    obtain ⟨q, ⟨y, hy, hgy⟩, hq⟩ := hg
    apply hdis g
    exact ⟨q.val, ⟨y.val, hy, congrArg Subtype.val hgy⟩, hq⟩

end WP.V5.Stage1.CorePI1
