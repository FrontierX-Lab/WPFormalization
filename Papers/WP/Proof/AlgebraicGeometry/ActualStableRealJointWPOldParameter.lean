import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPClassParameter

/-! Ordinary quotient charts are honest upper-half-plane coordinates. -/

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

theorem old_parameter (q : WP.Geometry.HyperbolicModel.OrbitSurface Γ)
    (p : FilledPoint Γ) (hp : p ∈ (chartAt ℂ (oldPoint Γ q)).source) :
    ∃ w : ℍ, ↑w = chartAt ℂ (oldPoint Γ q) p ∧ p = oldPoint Γ (OrbitSurface.projection Γ w) := by
  change p ∈ (oldFilledChart Γ q).source at hp
  have h : p ∈ (oldInclusionPartial Γ).target := hp.1
  rw [oldInclusionPartial_target] at h
  obtain ⟨r, rfl⟩ := h
  have hr := (oldPoint_mem_oldChart_source Γ q r).mp hp
  let a := OrbitSurface.representative Γ q
  let l := OrbitSurface.localInverse Γ a
  refine ⟨l r, ?_, ?_⟩
  · change _ = oldFilledChart Γ q (oldPoint Γ r)
    rw [oldFilledChart_oldPoint]
    rfl
  · have hr' : r ∈ l.source := hr.1
    have he := l.left_inv hr'
    rw [show l.symm = OrbitSurface.projection Γ from OrbitSurface.localInverse_symm Γ a] at he
    exact congrArg (oldPoint Γ) he.symm

theorem centre_zero (c : ParabolicCuspClass Γ) :
    chartAt ℂ (newPoint Γ c) (newPoint Γ c) = 0 := by
  have hz : ‖(0 : ℂ)‖ < fillRadius := by
    rw [norm_zero]
    exact cuspDiskRadius_pos fillCut
  have he := centerFilledChart_on_disk Γ c ⟨0, hz⟩
  rw [show centerChart Γ c ⟨0, hz⟩ = newPoint Γ c by simp [centerChart]] at he
  exact he

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
