import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAdaptedLift
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetExact
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedLocalComplex

/-! Old and jet columns in any order of retained markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ArbitraryLogarithmic WP.Geometry.Prestable

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

variable {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {k : Fin (n + 1)} (c : Chart F k)
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F k))

open Retained.Valuation
local notation "G" => kept F k h

variable {d r : ℕ}

structure Extension (x : SectionBasis G d r) where
  frame : SectionBasis F d (r + d)
  old_val (j : Fin r) : frame.val (Fin.castAdd d j) = raiseSection F k h (x.val j)
  jet_val (j : Fin d) :
    letI := c.algebra
    c.readJet d (frame.val (Fin.natAdd r j)) = Jets.mk (R := R) c.t d (c.t ^ j.val)

theorem extension_exists [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (hd : 2 ≤ d) (x : SectionBasis G d r) :
    Nonempty (c.Extension h x) := by
  let _ := c.algebra
  have hm := raiseSection_grade F k h d
  have hk : Kills (actualStablePowerPiece G d) (raiseSection F k h) (c.readJet d) :=
    fun a ha => (raise_exact F k h c d _ (hm a ha)).mpr ⟨_,ha,rfl⟩
  obtain ⟨y,hy,hs,ho,hn⟩ := Jets.lift_family (actualStablePowerPiece G d)
    (actualStablePowerPiece F d) (raiseSection F k h) (c.readJet d) x.val (c.basis d)
    (raiseSection_embedding F k h).injective hm hk
    (fun b hb => (raise_exact F k h c d b hb).mp) (c.covers_complex hr d hd)
    x.independent x.span (c.basis d).linearIndependent (c.basis d).span_eq
  refine ⟨⟨⟨y,hy,hs⟩,ho,?_⟩⟩
  intro j
  refine (hn j).trans ?_
  unfold Chart.basis Jets.jetBasis
  rw [Module.Basis.mk_apply]
  rfl

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
