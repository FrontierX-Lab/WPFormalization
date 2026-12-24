import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkingEnds

/-! A filling respecting the given deck marking, with no analytic hypothesis on the marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

theorem marked_homeomorph :
    ∃ (F : ℍ ≃ₜ ℍ) (J : CompleteSurface R.val ≃ₜ CompleteSurface G₀),
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = ρ.val.hom a • F z) ∧
      (∀ z, J (referenceProjection R z) = oldPoint Δ₀ (π₀ Δ₀ (F z))) ∧
      ∀ i, J (referenceCentre P i) = markedCentre ρ i := by
  obtain ⟨F, _, he⟩ := ρ.property.marking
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
  have hc := marking_contracts (finite_area ρ) F E hE H hH
  obtain ⟨K, hk⟩ := marking_filling ρ F he hc
  exact ⟨F, K, he, hk⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
