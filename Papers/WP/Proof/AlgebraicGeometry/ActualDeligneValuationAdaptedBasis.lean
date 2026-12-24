import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAdaptedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationOldComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLocalComplex

/-! Integral adapted bases for the generic comparison between two stable models. -/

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

variable {V : Type} [CommRing V]
    {K : Type} [CommRing K] [Algebra V K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)


variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))) ≅
      kept (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)
variable (c : Chart G k) {r : ℕ} (x : SectionBasis F d r)

structure AdaptedBasis where
  val : Fin (r + d) → ringOf G
  independent : LinearIndependent V val
  span : Submodule.span V (Set.range val) = actualStablePowerPiece G d
  old_eq (j : Fin r) :
    pull G t (val (Fin.castAdd d j)) = oldToGeneric F G k h e (x.val j)
  jet_eq (j : Fin d) :
    letI := c.algebra
    c.readJet d (val (Fin.natAdd r j)) = c.basis d j

include hr hd in
theorem adapted_of_integral [IsLocalRing V] [Algebra ℂ V] [IsLocalRing K]
    (hi : Function.Injective (algebraMap V K))
    (hU : ∀ a ∈ actualStablePowerPiece F d, ∃ y ∈ actualStablePowerPiece G d,
      pull G t y = raiseSection W k h (forward e (pull F t a)))
    (hL : ∀ y ∈ actualStablePowerPiece G d, ∀ z ∈ actualStablePowerPiece E d,
      pull G t y = raiseSection W k h z →
        ∃ a ∈ actualStablePowerPiece F d, pull F t a = forward e.symm z) :
    Nonempty (AdaptedBasis F G k h e c x) := by
  let _ := c.algebra
  have he (y : ringOf G) (hy : y ∈ actualStablePowerPiece G d) :
      c.readJet d y = 0 ↔ ∃ z ∈ actualStablePowerPiece F d,
        pull G t y = oldToGeneric F G k h e z := by
    simp only [old_apply]
    exact kernel_iff F G k h e hr hd hi c y hy (hL y hy)
  have hu (z : ringOf F) (hz : z ∈ actualStablePowerPiece F d) :
      ∃ y ∈ actualStablePowerPiece G d, pull G t y = oldToGeneric F G k h e z := by
    rw [old_apply]
    exact hU z hz
  obtain ⟨w,hw,hv,ho,hj⟩ := lift_of_exact (actualStablePowerPiece F d)
    (actualStablePowerPiece G d) (oldToGeneric F G k h e) (pull G t)
    (old_scalars F G k h e) (old_faithful F G k h e hr hd hi)
    (pull_equal G hi (Nat.lt_succ_of_lt hr) hd)
    (c.readJet d) x.val he hu (c.covers_complex hr d hd) x.independent x.span (c.basis d)
  exact ⟨⟨w,hw,hv,ho,hj⟩⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
