import Papers.WP.Proof.AlgebraicGeometry.ActualBranchClosedNodality

/-! Stable reduction of every smooth unmarked generic curve in genus at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

open StableBranchCover WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
  [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))


theorem stable_reduction {g : ℕ} (hg : 2 ≤ g) : StableReal.SmoothUnmarked g V K := by
  let _ : CharZero K :=
    charZero_of_injective_ringHom ((algebraMap V K).comp (algebraMap ℂ V)).injective
  exact smooth_unmarked hg (fun F hs => closed_test F hs)
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
