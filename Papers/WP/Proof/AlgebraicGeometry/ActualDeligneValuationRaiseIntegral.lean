import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAlignedRaise

/-! The old sections and the kernel of jets yield the same valuation lattice. -/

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

variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))) ≅
      kept (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k h)

local notation "E" => kept W k h

theorem raise_integral [IsAlgClosed K]
    {d r : ℕ} (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d)
    (v : Fin r → ringOf G) (hv : ∀ i, v i ∈ actualStablePowerPiece G d)
    (hi : LinearIndependent (ResidueField V) (fun i => pull G res (v i)))
    (hz : raiseSection W k h (forward e (pull F t x)) ∈
      Submodule.span K (Set.range (fun i => pull G t (v i)))) :
    ∃ y ∈ actualStablePowerPiece G d,
      pull G t y = raiseSection W k h (forward e (pull F t x)) := by
  let f : (W).prestable.curve ⟶ (U).prestable.curve := e.inv.iso.hom
  let _ : IsIso f := by unfold f; infer_instance
  refine integral_section F G f e.inv.hom_over x hx v hv hi _ hz ?_
  intro L _ s hs
  exact Aligned.trans (G := E) (v := s) (y := forward e (pull F t x))
    (aligned_forward e s (pull F t x))
    (aligned_raise W k h s (off_section W k s) (forward e (pull F t x)))

theorem lower_integral [IsAlgClosed K]
    {d r : ℕ} (x : ringOf G) (hx : x ∈ actualStablePowerPiece G d)
    (v : Fin r → ringOf F) (hv : ∀ i, v i ∈ actualStablePowerPiece F d)
    (hi : LinearIndependent (ResidueField V) (fun i => pull F res (v i)))
    (z : ringOf E) (he : pull G t x = raiseSection W k h z)
    (hz : forward e.symm z ∈ Submodule.span K (Set.range (fun i => pull F t (v i)))) :
    ∃ y ∈ actualStablePowerPiece F d, pull F t y = forward e.symm z := by
  let f : (U).prestable.curve ⟶ (W).prestable.curve := e.hom.iso.hom
  let _ : IsIso f := by unfold f; infer_instance
  refine integral_section G F f e.hom.hom_over x hx v hv hi _ hz ?_
  intro L _ s hs
  rw [he]
  exact Aligned.trans (aligned_lower W k h (s ≫ f) (off_section W k (s ≫ f)) z)
    (aligned_forward e.symm s z)

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
