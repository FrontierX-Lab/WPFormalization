import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAdmissible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMarked

/-! Match the original marking to the actual peripheral system of its image. -/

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

open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.WPSource

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀

theorem marking_filling (F : ℍ ≃ₜ ℍ)
    (he : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z)
    (h : ContractsEnds F (linearGroup R.val)) :
    ∃ J : CompleteSurface R.val ≃ₜ CompleteSurface G₀,
      (∀ z, J (referenceProjection R z) = oldPoint Δ₀ (π₁ (F z))) ∧
        ∀ i, J (referenceCentre P i) = markedCentre ρ i := by
  let S := G₀
  let e : Deck R.val ≃* Deck S := markedImageDeckEquiv (completeMarking ρ)
  have hF : ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = (e a : PSL2) • F z := he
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
  let : CompactSpace (FilledPoint r.group) := reference_compact R
  let σ := peripheralCuspClassEquiv R.val r P
  let Q := markedImagePeripheral (completeMarking ρ)
  refine extend_filling F E hE h H hH σ (ends ρ) ?_
  intro i
  refine ⟨peripheralPrimitive R.val r P i, peripheralPrimitive S s Q i, rfl, rfl, ?_⟩
  change s.equivalence.symm (e (r.equivalence (r.equivalence.symm (P.generator i)))) =
    s.equivalence.symm (e (P.generator i))
  rw [r.equivalence.apply_symm_apply]

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
