import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationIntegralSection

/-! Transport of integral sections across a generic alignment. -/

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

section Lift
variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] {g n d r : ℕ}
    (G : StableMarkedCurveFamily (pt V) g n)

private theorem integral_map (q : pt K ⟶ pt V) (hq : q = Spec.algebraMap V K)
    (v : Fin r → ringOf G)
    (hv : ∀ i, v i ∈ actualStablePowerPiece G d)
    (hi : LinearIndependent (ResidueField V)
      (fun i => pull G (Spec.algebraMap V (ResidueField V)) (v i)))
    (z : ringOf (cartesianStableFamily G q))
    (hz : z ∈ Submodule.span K (Set.range (fun i => pull G q (v i))))
    (h : ∀ y ∈ actualStablePowerPiece G d, ∀ a ∈ maximalIdeal V,
      pull G q y = algebraMap V K a • z → pull G (Spec.algebraMap V (ResidueField V)) y = 0) :
    ∃ y ∈ actualStablePowerPiece G d, pull G q y = z := by
  subst q
  exact integral_of_reduction G v hv hi z hz h

end Lift

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g m)
    (G : StableMarkedCurveFamily (pt V) g n)

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

theorem integral_section [IsAlgClosed K]
    (f : (W).prestable.curve ⟶ (U).prestable.curve) [IsIso f]
    (hf : f ≫ (U).prestable.projection = (W).prestable.projection)
    {d r : ℕ} (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (v : Fin r → ringOf G) (hv : ∀ i, v i ∈ actualStablePowerPiece G d)
    (hi : LinearIndependent (ResidueField V)
      (fun i => pull G (Spec.algebraMap V (ResidueField V)) (v i)))
    (z : ringOf W) (hz : z ∈ Submodule.span K (Set.range (fun i => pull G t (v i))))
    (h : ∀ {L : Type} [Field L] (s : pt L ⟶ (W).prestable.curve) [Flat s],
      Aligned U W (s ≫ f) s (pull F t x) z) :
    ∃ y ∈ actualStablePowerPiece G d, pull G t y = z := by
  refine integral_map G t rfl v hv hi z hz ?_
  intro y hy a ha he
  exact reduction F G f hf x hx y hy z a ha (@h) he

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
