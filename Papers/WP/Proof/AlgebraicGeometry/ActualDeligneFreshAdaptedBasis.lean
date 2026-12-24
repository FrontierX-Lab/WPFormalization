import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneBasisLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetExactness
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetPowerComparison

/-! Actual power bases extending all old sections by prescribed local monomials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

local notation "V" => Subtype.val (Chart.U c)


variable {r d : ℕ}

structure Extension (x : SectionBasis (old F h) d r) where
  frame : SectionBasis F d (r + d)
  old_val (j : Fin r) : frame.val (Fin.castAdd d j) = extend F h (x.val j)
  jet_val (j : Fin d) :
    letI := c.algebra
    c.readJet d (frame.val (Fin.natAdd r j)) = Jets.mk (R := R) c.t d (c.t ^ j.val)

theorem extension_of_surjective (x : SectionBasis (old F h) d r)
    (surj : letI := c.algebra; CoversJets (actualStablePowerPiece F d) (c.readJet d)) :
    Nonempty (c.Extension x) := by
  let := c.algebra
  obtain ⟨y,hy,hs,ho,hn⟩ := Jets.lift_family (actualStablePowerPiece (old F h) d)
    (actualStablePowerPiece F d) (extend F h) (c.readJet d) x.val (Jets.jetBasisVector c.t d)
    (extend_injective F h) (fun _ hx => extend_grade F h d hx)
    (c.kills d) (c.recovers d) surj x.independent x.span
    (Jets.jetBasis_independent c.t c.evaluation c.kernel c.regular d)
    (Jets.jetBasis_span c.t c.evaluation c.kernel d)
  exact ⟨⟨⟨y,hy,hs⟩,ho,hn⟩⟩

theorem Extension.zero (x : SectionBasis (old F h) d r)
    (z : c.Extension x) (j : Fin r) :
    c.readJet d (z.frame.val (Fin.castAdd d j)) = 0 := by
  rw [z.old_val]
  exact c.vanishing d (x.mem j)

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
