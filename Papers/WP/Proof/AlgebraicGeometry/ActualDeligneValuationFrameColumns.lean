import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAdaptedBasis

/-! The comparison and monomial columns in the resulting frame. -/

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
variable {F G k h e} {c : Chart G k} {r : ℕ} {x : SectionBasis F d r}

namespace AdaptedBasis
variable (a : AdaptedBasis F G k h e c x)

def frame : SectionBasis G d (r + d) := ⟨a.val,a.independent,a.span⟩

theorem frame_val (j : Fin (r + d)) : a.frame.val j = a.val j := rfl

theorem old (j : Fin r) :
    pull G t (a.frame.val (Fin.castAdd d j)) =
      raiseSection W k h (forward e (pull F t (x.val j))) := by
  rw [a.frame_val, a.old_eq, old_apply]

theorem jet (j : Fin d) :
    letI := c.algebra
    c.readJet d (a.frame.val (Fin.natAdd r j)) = Jets.mk (R := V) c.t d (c.t ^ j.val) := by
  let _ := c.algebra
  rw [a.frame_val, a.jet_eq]
  unfold Chart.basis Jets.jetBasis
  rw [Module.Basis.mk_apply]
  rfl

end AdaptedBasis
end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
