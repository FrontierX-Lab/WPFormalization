import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Every actual deck translate of a genuine core lift has the explicit
uniform raw height bound in any signed primitive parabolic frame. -/
theorem core_orbit_frame_height_le (Γ : Subgroup SL(2, ℝ))
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (a : Γ) :
    (P⁻¹ • (a • o)).im ≤ |q| / (2 * Real.sinh (1 / 8)) := by
  apply le_of_not_gt
  intro hh
  have hhor : P⁻¹ • (a • o) ∈ horoball q (1 / 8) := hh
  have hdisp : a • o ∈ displacementRegion γ (1 / 8) := by
    have hmem := (signed_mem_horoball_iff (inFrame P γ) q (1 / 8)
      hform (by norm_num) (P⁻¹ • (a • o))).mp hhor
    have hm := (displacementRegion_inFrame P γ (1 / 8) (P⁻¹ • (a • o))).mpr hmem
    simpa only [smul_inv_smul] using hm
  exact ho ⟨a • o, OrbitSurface.projection_smul Γ a o, γ, hγ.1, hγ.2.1, hdisp⟩

end WP.Geometry.HyperbolicDirichlet
