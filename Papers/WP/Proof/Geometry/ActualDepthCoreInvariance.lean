import Papers.WP.Proof.Geometry.ActualTruncatedFrontier

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- Every original quotient subset has a genuinely Γ-invariant preimage; in particular
no selected cusp frame or literal height needs to agree under a deck transformation. -/
theorem projection_preimage_smul_iff (Γ : Subgroup SL(2, ℝ)) (K : Set (OrbitSurface Γ))
    (a : Γ) (z : ℍ) : a • z ∈ OrbitSurface.projection Γ ⁻¹' K ↔
      z ∈ OrbitSurface.projection Γ ⁻¹' K := by
  change OrbitSurface.projection Γ (a • z) ∈ K ↔ OrbitSurface.projection Γ z ∈ K
  rw [OrbitSurface.projection_smul]

/-- The original same-δ core lift is invariant under EVERY original Γ element. -/
theorem deepCore_lift_smul_iff (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) (a : Γ) (z : ℍ) :
    OrbitSurface.projection Γ (a • z) ∈ deepParabolicTruncation Γ δ ↔
      OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ δ := by
  rw [OrbitSurface.projection_smul]

/-- The same intrinsic core test is transported by equality of original quotient points. -/
theorem deepCore_lift_iff_of_projection_eq (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) (z w : ℍ)
    (h : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) :
    OrbitSurface.projection Γ z ∈ deepParabolicTruncation Γ δ ↔
      OrbitSurface.projection Γ w ∈ deepParabolicTruncation Γ δ := by rw [h]

/-- The actual original Γ action restricts to a real homeomorphism of each original
quotient preimage, using the original subspace topology. -/
def quotientPreimageDeckHomeomorph (Γ : Subgroup SL(2, ℝ)) (K : Set (OrbitSurface Γ))
    (a : Γ) : (OrbitSurface.projection Γ ⁻¹' K) ≃ₜ (OrbitSurface.projection Γ ⁻¹' K) where
  toFun z := ⟨a • z.val, (projection_preimage_smul_iff Γ K a z.val).mpr z.property⟩
  invFun z := ⟨a⁻¹ • z.val, (projection_preimage_smul_iff Γ K a⁻¹ z.val).mpr z.property⟩
  left_inv z := Subtype.ext (inv_smul_smul a z.val)
  right_inv z := Subtype.ext (smul_inv_smul a z.val)
  continuous_toFun := ((continuous_const_smul a).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul a⁻¹).comp continuous_subtype_val).subtype_mk _

/-- A pairing may move D itself; core membership is retained independently of D. -/
theorem truncatedCell_mem_of_deck (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (δ : ℝ) (a : Γ)
    (z : ℍ) (hz : z ∈ actualTruncatedCell Γ o δ) (haD : a • z ∈ dirichletCell Γ o) :
    a • z ∈ actualTruncatedCell Γ o δ :=
  ⟨haD, (deepCore_lift_smul_iff Γ δ a z).mpr hz.2⟩

end WP.Geometry.HyperbolicDirichlet
