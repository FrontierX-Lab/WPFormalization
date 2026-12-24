import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationLattice
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetExact
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLocalOldImage
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePowerMatrix

/-! The integral old lattice is exactly the kernel of the jet map. -/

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

private theorem undo_comp {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (g : B →+* A) (e : g.comp f = RingHom.id _) (x : A) :
    g (f x) = x :=
  RingHom.congr_fun e x

private theorem inverse_forward {R : Type} [CommRing R]
    {F H : StableMarkedCurveFamily (pt R) g n}
    (a : F ≅ H) (z : ringOf H) : forward a (forward a.symm z) = z := by
  have he := forward_comp a.symm a
  rw [Iso.symm_self_id,forward_id] at he
  exact undo_comp (forward a.symm) (forward a) he z

include hr hd in
theorem kernel_iff [IsLocalRing V] [IsLocalRing K] [Algebra ℂ V]
    (hi : Function.Injective (algebraMap V K))
    (c : Chart G k) (y : ringOf G) (hy : y ∈ actualStablePowerPiece G d)
    (hl : ∀ z ∈ actualStablePowerPiece E d, pull G t y = raiseSection W k h z →
      ∃ a ∈ actualStablePowerPiece F d, pull F t a = forward e.symm z) :
    c.readJet d y = 0 ↔ ∃ x ∈ actualStablePowerPiece F d,
      pull G t y = raiseSection W k h (forward e (pull F t x)) := by
  have ht := c.local_old_image hi h hr hd y hy
  constructor
  · intro he₀
    obtain ⟨z,hz,he⟩ := ht.mp he₀
    obtain ⟨x,hx,hx'⟩ := hl z hz he.symm
    refine ⟨x,hx,?_⟩
    exact he.symm.trans (congrArg (raiseSection W k h)
      ((congrArg (forward e) hx').trans (inverse_forward e z)).symm)
  · rintro ⟨x,hx,he⟩
    apply ht.mpr
    exact ⟨forward e (pull F t x),(forward_mem e _).mpr (pull_mem F t hr hd x hx),he.symm⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
