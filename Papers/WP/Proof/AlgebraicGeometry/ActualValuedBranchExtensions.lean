import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTargetLabels
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedControlledExtensions

/-! Extend the ordered marked target of the finite branched cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

open WP.Geometry.RelativeP1 SepTree

namespace Boundary

variable [IsAlgClosed K] (B : Boundary K) (R : Type) [CommRing R] [IsDomain R]
  [ValuationRing R] [Algebra ℂ R] [Algebra R K] [IsFractionRing R K]

local notation "ρ" => AxisChart.parameter (0 : R)
local notation "η" => Spec.algebraMap R K

/-- The original stable branch target is the generic fibre, with the very same labels.
The model retains two marked sections on each new tail and the three initial anchors. -/
theorem extension (y : k ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ (I : Type) (_ : Finite I) (e : Option I ≃ Fin B.size) (x : I → R)
      (D : Model ρ x) (u : (B.family y).prestable.curve ⟶ D.src),
      IsPullback u (B.family y).prestable.projection D.projection η ∧
      (∀ i, (B.family y).prestable.marks i ≫ u = η ≫ D.marks (e.symm i)) ∧
      MarkedChain (toBase ℂ R ρ) D.down (points R ρ x) D.marks ∧
      (∃ i j, x i = 0 ∧ x j = 1) := by
  obtain ⟨I, iI, hI, e, z, hz, he⟩ := B.labels
  obtain ⟨x, D, u, hu, hw, hc, h01⟩ := extend_controlled R ρ z hz
  refine ⟨I, inferInstance, e, x, D, u, hu, ?_, hc, h01⟩
  intro i
  change B.marks i ≫ u = _
  rw [← hw, ← he, e.apply_symm_apply]

end Boundary

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
