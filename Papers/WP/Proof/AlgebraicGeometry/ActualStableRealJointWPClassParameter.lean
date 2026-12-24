import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedDensity
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.NativeComplex

/-! Exact upper-half-plane parameters of the original filled cusp chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel (OrbitSurface)
variable (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

open WP.Geometry.HyperbolicModel

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem class_parameter (γ : Γ) (P : SL₂) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (v : PuncturedDisk fillRadius) (w : ℍ)
    (he : qParam |q| w = v.val) :
    cuspDiskInclusion Γ γ P q hform hq fillCut fillCut_pos v =
      OrbitSurface.projection Γ (P • w) := by
  let u : ℍ := P • w
  have hu : upstairsCuspQ P q u = v.val := by
    change qParam |q| (P⁻¹ • (P • w) : ℍ) = v.val
    rw [inv_smul_smul]
    exact he
  have hcu : OrbitSurface.projection (Subgroup.zpowers (γ : SL₂)) u ∈
      cyclicCusp γ fillCut := by
    apply (cyclicCusp_iff_disk_radius P γ q hform hq fillCut fillCut_pos _).mpr
    rw [parabolicDiskHomeomorph_projection, hu]
    exact v.property.2
  have hd := (projection_mem_cyclicCusp γ fillCut u).mp hcu
  have hi : cyclicCuspDiskHomeomorph P γ q hform hq fillCut fillCut_pos
      ⟨OrbitSurface.projection (Subgroup.zpowers (γ : SL₂)) u, hcu⟩ = v := by
    apply Subtype.ext
    exact (cyclicCuspDiskHomeomorph_projection P γ q hform hq fillCut fillCut_pos u hd).trans hu
  rw [← hi]
  exact cuspDiskInclusion_projection Γ γ P q hform hq fillCut fillCut_pos u hd

theorem centre_parameter (c : ParabolicCuspClass Γ) (z : ℂ)
    (hz : ‖z‖ < fillRadius) (w : ℍ) (he : qParam |cuspClassShift Γ c| w = z) :
    (chartAt ℂ (newPoint Γ c)).symm z =
      oldPoint Γ (OrbitSurface.projection Γ (cuspClassFrame Γ c • w)) := by
  let v : PuncturedDisk fillRadius := ⟨z, he ▸ qParam_ne_zero _, hz⟩
  change (centerFilledChart Γ c).symm z = _
  rw [centerFilledChart_symm_apply Γ c z hz, show centerChart Γ c ⟨z, hz⟩ =
    oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c v) from centerChart_puncture Γ c v]
  exact congrArg (oldPoint Γ) (class_parameter Γ _ _ _ (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) v w he)

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
