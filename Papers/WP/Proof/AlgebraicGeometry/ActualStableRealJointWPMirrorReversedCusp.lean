import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorAdmissible

/-! Reversal of all puncture generators preserves the complete parabolic locus. -/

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

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex
namespace Mirror

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "Δ₀" => linearGroup R.val
local notation "Word" => Deck R.val
local notation "Ref" => CompleteSurface R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
open WP.V5.GenuineChildCut

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP

theorem reversed_parabolic (e : MulAut (Deck R.val))
    (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) (a : Word) :
    IsParabolicPSL (e a : PSL2) ↔ IsParabolicPSL (a : PSL2) := by
  rw [P.complete, P.complete]
  constructor
  · rintro ⟨i,d,m,hm,ha⟩
    obtain ⟨b,hb⟩ := isConj_iff.mp (he i)
    refine ⟨i,e.symm (d * b⁻¹),-m,neg_ne_zero.mpr hm,?_⟩
    apply e.injective
    rw [ha,map_mul,map_mul,map_inv,map_zpow,e.apply_symm_apply,← hb]
    have hh := map_zpow (MulAut.conj b) (P.generator i)⁻¹ (-m)
    simp only [MulAut.conj_apply,zpow_neg,inv_zpow,inv_inv] at hh
    rw [zpow_neg, ← hh]
    group
  rintro ⟨i,d,m,hm,ha⟩
  obtain ⟨b,hb⟩ := isConj_iff.mp (he i)
  refine ⟨i,e d * b,-m,neg_ne_zero.mpr hm,?_⟩
  rw [ha,map_mul,map_mul,map_inv,map_zpow,← hb]
  have hh := map_zpow (MulAut.conj b) (P.generator i)⁻¹ m
  simp only [MulAut.conj_apply,inv_zpow] at hh
  rw [← hh,zpow_neg]
  group

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
