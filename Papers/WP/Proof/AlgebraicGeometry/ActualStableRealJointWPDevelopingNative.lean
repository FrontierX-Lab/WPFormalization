import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingType
import Papers.WP.Proof.Local.CosetUnfolding.PhysicalCovolume
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

/-! Finite quotient area and parabolic equivalence for the original PSL deck representation. -/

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

theorem native_peripheral (R : CofiniteSurfaceGroup) (S : SurfaceGroup)
    (F : ℍ ≃ₜ ℍ) (e : Deck R.val ≃* Deck S)
    (hF : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = (e a : PSL2) • F z)
    (h : ContractsEnds F (linearGroup R.val)) :
    IsCofinite S ∧ ∀ a : Deck R.val, IsParabolicPSL (e a : PSL2) ↔ IsParabolicPSL (a : PSL2) := by
  let r := classicalLift (Deck R.val) R.val.property.2
  let s := classicalLift (Deck S) S.property.2
  let E := (r.equivalence.trans e).trans s.equivalence.symm
  let : DiscreteTopology r.group := discreteLinear R.val
  let : IsCancelSMul r.group ℍ := freeLinear R.val
  let : DiscreteTopology s.group := discreteLinear S
  let : IsCancelSMul s.group ℍ := freeLinear S
  have hE (a : r.group) (z : ℍ) : F (a • z) = E a • F z := by
    change F ((a : SL(2, ℝ)) • z) = (E a : SL(2, ℝ)) • F z
    rw [← lift_action R.val r a, ← lift_action S s (E a)]
    change F ((r.equivalence a : PSL2) • z) =
      (s.equivalence (s.equivalence.symm (e (r.equivalence a))) : PSL2) • F z
    rw [s.equivalence.apply_symm_apply, hF]
  obtain ⟨J, hj⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant R.val S F e hF
  let A := liftHomeomorph R.val r
  let B := liftHomeomorph S s
  let H := A.trans (J.trans B.symm)
  have hH (z : ℍ) : π₀ s.group (F z) = H (π₀ r.group z) := by
    apply B.injective
    change projection S (F z) = B (B.symm (J (projection R.val z)))
    rw [B.apply_symm_apply, hj]
  have hf : μ₀ r.group univ ≠ ⊤ := by rw [actual_lift_total_area R.val]; exact R.property.2
  have hg := cofinite_of_ends F E hE h H hH hf
  refine ⟨⟨CosetUnfolding.actual_area_ne_zero S, ?_⟩, ?_⟩
  · rwa [← actual_lift_total_area S s]
  intro a
  obtain ⟨b, rfl⟩ := r.equivalence.surjective a
  have hb : s.equivalence (E b) = e (r.equivalence b) := s.equivalence.apply_symm_apply _
  rw [← hb, parabolic_lift_iff S s, parabolic_lift_iff R.val r]
  exact type_iff F E hE H hH hf hg b

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
