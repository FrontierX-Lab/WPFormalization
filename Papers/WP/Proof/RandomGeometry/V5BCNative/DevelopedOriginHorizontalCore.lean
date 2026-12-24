import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalReach
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCuspDepthJoint

/-! Uniform horizontal reach is valid on the same actual retained core
used by the full-area coupling and the compact metric limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicMargulis

/-- Every point of the actual retained core reaches a finite point of
the true red graph within a uniformly logarithmic quotient distance. -/
theorem finiteOrigin_actual_core_reaches_red
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (z : ℍ)
    (hz : finiteOriginUnitCuspDepth F t z = 0) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let H := originRedHeight R.cusps.lift.group P
    ∃ b : ℍ, b.re ∈ Icc (0:ℝ) 1 ∧ b.im = H b.re ∧
      dist (π z) (π (P • b)) ≤
        2*Real.log (t.val.1.numLeaves:ℝ)+10+Real.log (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
  intro R P π H
  let w := P⁻¹ • finiteOriginLift F (t,z)
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let z₀ := finiteOriginLift F (t,z)
  have hZ : z₀ ∈ originSectionRegion Δ P := finiteOriginLift_mem_originSection F (t,z)
  have hX : w.re ∈ Icc (0:ℝ) 1 := ⟨hZ.1.1,hZ.1.2.le⟩
  have hUpper : w.im ≤ 1 := finiteOrigin_core_developed_height_le_one F t z hz
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hW : w ∈ originHeightCell Δ P := by
    intro a
    have he : inFrame P (a : SL(2,ℝ)) • w = P⁻¹ • (a • z₀) := by
      unfold w inFrame
      rw [mul_smul,mul_smul,smul_inv_smul]
      rfl
    rw [he]
    exact hZ.2.1 a
  have hBottom : H w.re ≤ w.im := (originHeightCell_mem_iff_redHeight Δ P g hg hForm w).mp hW
  have hLift : π z₀ = π z :=
    (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective (finiteCofiniteGroup F t).val
      R.cusps.lift).injective (projection_finiteOriginLift F (t,z))
  have hZ₀ : P • w = z₀ := smul_inv_smul P _
  have hDist (b : ℍ) : dist (π z) (π (P • b)) ≤ dist w b := by
    rw [←hLift,←hZ₀]
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _).trans_eq
      ((isometry_smul ℍ P).dist_eq w b)
  obtain ⟨b,hb,hHeight,hDist'⟩ := finiteOrigin_horizontal_reach_actual_red F t w hX hUpper hBottom
  exact ⟨b,hb,hHeight,(hDist b).trans hDist'⟩

end WP.V5.Brownian.BC
