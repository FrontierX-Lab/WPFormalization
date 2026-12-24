import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshChart
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionChartEvaluation

/-! The actual extension lands in the kernel of the full length-d Cartier jet map. -/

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


abbrev algebra : Algebra R Γ(F.prestable.curve, V) :=
  (affineGroundConstants F.prestable.projection V).hom.toAlgebra

def evaluation :
    letI := c.algebra
    Γ(F.prestable.curve, V) →ₐ[R] R :=
  actualMarkedOpenEvaluationAlgHom F.prestable.projection (last F)
    (F.prestable.section_eq (Fin.last n)) V c.contains.ge

theorem kernel :
    letI := c.algebra
    RingHom.ker c.evaluation.toRingHom = Ideal.span {c.t} := by
  let := c.algebra
  exact (augmentation F.prestable.projection (last F) (F.prestable.section_eq (Fin.last n))
    c.U c.contains).trans c.equation

def basis (d : ℕ) :
    letI := c.algebra
    Module.Basis (Fin d) R (Jets.Q c.t d) := by
  letI := c.algebra
  exact Jets.jetBasis c.t c.evaluation c.regular c.kernel d

def readJet (d : ℕ) :
    letI := c.algebra
    ringOf F →ₗ[R] Jets.Q c.t d :=
  jet P B F.prestable.projection c.hj c.t d

end Chart

end Fresh


end WP.AlgebraicGeometry.MarkedCurves.Deligne
