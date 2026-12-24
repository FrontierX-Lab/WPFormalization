import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRegular

/-! Embedding the retained logarithmic algebra and evaluating the omitted jets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog

open Scheme.IdealSheafData
open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal.Comparison

variable {R : Type} [CommRing R] {g n : ℕ} (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (k : Fin (n + 1))

local notation "Y" => Relative.retained F k
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase F

open ArbitraryLogarithmic Coefficients
local notation "O" => Relative.O F k (logarithmicFiniteFrames Y)
local notation "P" => Fresh.coverOf F
local notation "A" => LogarithmicFiniteFrames.frame (logarithmicFiniteFrames Y)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame
  (actualStableLogarithmicFiniteFrames_arbitraryBase F)
local notation "ι" => inclusionLine F k

abbrev retainedRing := actualAffineSectionRing F.prestable.projection O (change O A)
abbrev retainedPower (d : ℕ) : Submodule R (retainedRing F k) :=
  actualAffineSectionRing_grade F.prestable.projection O (change O A) d

def extend : retainedRing F k →ₐ[R] ringOf F :=
  Coefficients.groundMap (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers F.prestable.projection

theorem extend_embedding :
    GradedEmbedding (retainedPower F k) (actualStablePowerPiece F) (extend F k) :=
  Coefficients.embedding (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers
    F.prestable.projection (fun i => value_regular F k _ _ _ (i := i) inf_le_right)

namespace Chart

variable {F k} (c : Chart F k)

local notation "V" => Subtype.val (Chart.U c)


abbrev algebra : Algebra R Γ(F.prestable.curve, V) :=
  (affineGroundConstants F.prestable.projection V).hom.toAlgebra

def evaluation :
    letI := c.algebra
    Γ(F.prestable.curve, V) →ₐ[R] R :=
  actualMarkedOpenEvaluationAlgHom F.prestable.projection (sectionAt F k)
    (F.prestable.section_eq k) V c.contains.ge

theorem kernel :
    letI := c.algebra
    RingHom.ker c.evaluation.toRingHom = Ideal.span {c.t} := by
  let := c.algebra
  exact (augmentation F.prestable.projection (sectionAt F k) (F.prestable.section_eq k)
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

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
