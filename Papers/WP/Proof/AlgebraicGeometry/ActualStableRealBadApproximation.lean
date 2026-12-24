import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealBadProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseRationalSequence

/-! From the absence of smooth complex points of the bad projection to orbit compactness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity

local notation:max "pt " R:max => Spec (CommRingCat.of R)

open Scheme.IdealSheafData WP.Geometry.Prestable

variable {X : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily X g n)
local notation "p" => F.prestable.projection
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable (r : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth r]

theorem dense_good [IsLocallyNoetherian X]
    (h : ∀ y : pt ℂ ⟶ bad F, y ≫ projection F ≫ r = 𝟙 _ →
      y (IsLocalRing.closedPoint ℂ) ∉ (projection F).smoothLocus) :
    Dense (good F : Set X) := by
  let _ : IsReduced X := actualSmooth_isReduced r
  rw [good_eq]
  exact dense_of_complex r (projection F) h

open StableReal ComplexEtale
variable (hr : 2 < 2 * g + n)

def transversality : Prop :=
  ∀ i : Charts hr, let B := families hr i
    let _ : Smooth B.ground := SmoothOfRelativeDimension.smooth (WP.dimension g n) _
    let _ : IsLocallyNoetherian B.base := LocallyOfFiniteType.isLocallyNoetherian B.ground
    ∀ y : pt ℂ ⟶ bad B.family, y ≫ projection B.family ≫ B.ground = 𝟙 _ →
      y (IsLocalRing.closedPoint ℂ) ∉ (projection B.family).smoothLocus

theorem approximation (h : transversality hr) : SmoothApproximation hr := by
  intro i
  let B := families hr i
  let _ : SmoothOfRelativeDimension (WP.dimension g n) B.ground := dimension_at hr i
  let _ : Smooth B.ground := SmoothOfRelativeDimension.smooth (WP.dimension g n) _
  let _ : IsLocallyNoetherian B.base := LocallyOfFiniteType.isLocallyNoetherian B.ground
  let _ : IsAffine B.base := affine hr i
  let _ : IsNoetherian B.base := { }
  have hc : IsCompact (good B.family : Set B.base) := NoetherianSpace.isCompact _
  refine ⟨good B.family, isCompact_iff_compactSpace.mp hc, good_smooth B.family, ?_⟩
  exact dense_rational_sequence (d := WP.dimension g n) B.ground _
    (dense_good B.family B.ground (h i))

end WP.AlgebraicGeometry.MarkedCurves.SmoothingDensity
