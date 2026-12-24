import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetUniversal
import Papers.WP.Proof.AlgebraicGeometry.ActualCountableStableAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationStableAtlasLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableExpansionChartAtlas

/-! An arbitrary valuation family with one mark admits its unmarked contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open StableMarkedFamilyOver
variable {T : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] {g : ℕ}
    (h : 2 < 2 * g) (Y : StableMarkedFamilyOver (pt ℂ) g 0) [Y.base.IsSeparated]

set_option maxRecDepth 5800 in
-- The marked curve of the expanded chart is the pulled-back universal section.
theorem expanded [CharZero K] (y : pt K ⟶ T) (D : StableMarkedCurveFamily T g 1)
    (t : T ⟶ (diagonalExpansion h Y).left.base)
    (w : D ⟶ cartesianStableFamily (diagonalExpansion h Y).left.family t) :
    Step y D := by
  let R := diagonalSection Y
  let _ : R.family.base.IsSeparated := by
    change Y.family.prestable.curve.IsSeparated
    let _ : IsProper Y.family.prestable.projection := Y.family.prestable.proper
    constructor
    have he : IsSeparated (Y.family.prestable.projection ≫ terminal.from Y.base) := inferInstance
    rwa [terminal.comp_from] at he
  exact universal_step R.family.family h y D (t ≫ R.point)
    (w ≫ ((cartesianStableFamilyComposition R.point t).app
      (stableUnpointedUniversalStableMarkedFamily R.family.family)).hom)

theorem expanded_lfp [LocallyOfFinitePresentation Y.ground] :
    LocallyOfFinitePresentation (diagonalExpansion h Y).left.ground := by
  let _ : LocallyOfFinitePresentation Y.family.prestable.projection := Y.family.prestable.lfp
  exact inferInstanceAs (LocallyOfFinitePresentation (Y.family.prestable.projection ≫ Y.ground))

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    [Algebra V K] [IsFractionRing V K]

set_option maxRecDepth 5800 in
-- One chart covers the entire valuation test via the section of its étale comparison.
include h in
theorem one (D : StableMarkedCurveFamily (pt V) g 1) : Step (Spec.algebraMap V K) D := by
  have h₀ : 2 < 2 * g + 0 := h
  obtain ⟨ι,Z,_,ha,hs,hc⟩ := PencilSlice.countable_atlas h₀
  let _ : ∀ i, IsAffine (Z i).base := ha
  let _ : ∀ i, Smooth (Z i).ground := hs
  have ht : chartAtlas Z := fun A => hc A.ground A.family
  let W := fun i => (diagonalExpansion h (Z i)).left
  let _ : ∀ i, LocallyOfFinitePresentation (W i).ground := fun i => expanded_lfp h (Z i)
  have hu : chartAtlas W := chartAtlas_diagonalExpansion h Z ht
  obtain ⟨i,t,_,⟨e⟩⟩ := valuation_model_of_chartAtlas K (Y := W) (by omega) hu
    (Spec.algebraMap ℂ V) D
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero (Spec.algebraMap V K)
    (Spec.algebraMap ℂ V ≫ Spec.algebraMap ℚ ℂ)
  exact expanded h (Z i) (Spec.algebraMap V K) D t e

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
