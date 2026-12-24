import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathDisk

/-! Lifting genuine marked fibre homeomorphisms to centered disk homeomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

local notation "M" F:max => Surface h₊ F
local notation "Y" F:max => retainedCurve hr F
local notation "U₀" => uniformizes hr
local notation "ρ₀" F:max => Classical.choose (U₀ (Y F))
local notation "Γ₀" F:max => linearGroup (markedImage (ρ₀ F))
local notation "R₀" F:max => develop hr U₀ (Y F)

local notation "T₀" F:max => UpperHalfPlane.toSL2R (centreLift hr F)

variable (D : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth D.prestable.projection]

theorem sheet_lift (J : M C ≃ₜ M D)
    (hj : ∀ i, J (marked h₊ i) = marked h₊ i) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, L w = (u w).val) ∧
      ∀ z, sheet hr D (L z) = J (sheet hr C z) := by
  obtain ⟨L,hL,he⟩ := lift_between (punctures hr C) (punctures hr D)
    ((filled hr C).trans J) (filled hr D) (fun i => by
      rw [Homeomorph.trans_apply,filled_marks,filled_marks,hj])
    (centreLift hr C) (centreLift hr D) (by
      change J (planar hr C _) = planar hr D _
      rw [centreLift_eq,centreLift_eq,hj])
  let e := Homeomorph.refl ℍ
  let A := T₀ C
  let B := (T₀ D)⁻¹
  obtain ⟨u,hu⟩ := diskMove_homeo A B e L
  have hB : B • L (e.symm (centreLift hr C)) = UpperHalfPlane.I := by
    rw [show e.symm (centreLift hr C) = centreLift hr C from rfl,hL]
    exact inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I _).symm
  refine ⟨diskMove A B e L, diskMove_zero A B e L (UpperHalfPlane.toSL2R_smul_I _) hB,
    ⟨u,fun w => (hu w).symm⟩,?_⟩
  intro z
  change planar hr D (diskLift (T₀ D) (diskRead B (L (diskLift A z)))) = _
  rw [show T₀ D = B⁻¹ from (inv_inv _).symm, diskLift_read]
  exact he (diskLift A z)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
