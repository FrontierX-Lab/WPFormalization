import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationDeterminant
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAdaptedExistence

/-! The triple of integral bases for the three powers of the logarithmic determinant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained



open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

local notation "res" => Spec.algebraMap V (ResidueField V)

variable [IsAlgClosed K] [Algebra ℂ V]
variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))) ≅
      kept (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n)
include hr in
theorem integral_triple_exists (c : Chart G k) (x : Triple F) :
    Nonempty (IntegralTriple F G t k h e c x) := by
  obtain ⟨a⟩ := adapted_exists F G k h e hr le_rfl c x.two
  obtain ⟨b⟩ := adapted_exists F G k h e hr (by decide) c x.three
  obtain ⟨w⟩ := adapted_exists F G k h e hr (by decide) c x.four
  exact ⟨⟨a,b,w⟩⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
