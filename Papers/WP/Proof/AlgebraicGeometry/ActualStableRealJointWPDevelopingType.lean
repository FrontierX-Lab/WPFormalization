import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingEscape
import Papers.WP.Proof.Local.RawRootedFibre.CuspElements
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledSurface

/-! Type preservation in both directions for the same marked equivariance. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold

local notation "Ω₀" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "μ₀" => WP.Geometry.HyperbolicModel.OrbitSurface.area

theorem parabolic_lift_iff (S : SurfaceGroup) (l : SL2Lift (Deck S)) (a : l.group) :
    IsParabolicPSL (l.equivalence a : PSL2) ↔ a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
  constructor
  · intro ha
    refine ⟨?_, parabolic_trace_in_lift S l a ha⟩
    rintro rfl
    exact isParabolicPSL_ne_one ha (by simp)
  · rintro ⟨h, ht⟩
    refine primitive_trace_two_parabolic ?_ _ (l.projects a) ht
    intro he
    exact h (l.equivalence.injective ((Subtype.ext he).trans (map_one l.equivalence).symm))

theorem type_iff (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z)
    (H : Ω₀ Γ ≃ₜ Ω₀ Δ)
    (hH : ∀ z, π₀ Δ (F z) = H (π₀ Γ z))
    (hf : μ₀ Γ univ ≠ ⊤) (hf' : μ₀ Δ univ ≠ ⊤) (a : Γ) :
    (e a ≠ 1 ∧ |Matrix.trace (e a : SL(2, ℝ)).val| = 2) ↔
      a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
  have hG (b : Δ) (z : ℍ) : F.symm (b • z) = e.symm b • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply, hF, e.apply_symm_apply, F.apply_symm_apply]
  have hi (z : ℍ) : π₀ Γ (F.symm z) = H.symm (π₀ Δ z) := by
    apply H.injective
    rw [H.apply_symm_apply, ← hH, F.apply_symm_apply]
  have hn : e a ≠ 1 ↔ a ≠ 1 := by rw [← e.injective.ne_iff (x := a) (y := 1), map_one]
  rw [hn]
  exact and_congr_right fun h => ⟨pull_parabolic F e hF H hH hf a h, fun ht =>
    pull_parabolic F.symm e.symm hG H.symm hi hf' (e a)
      (fun he => h (e.injective (he.trans (map_one e).symm))) (by rwa [e.symm_apply_apply])⟩

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
