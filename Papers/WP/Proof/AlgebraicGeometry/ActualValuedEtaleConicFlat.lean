import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchPrestable
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGeneralStability

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart WP.Geometry.Prestable
namespace EtaleAxis

variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)}
    {s : Spec (CommRingCat.of R) ⟶ S} (F : EtaleAxis p s) (d : R) (φ : R →+* K)
local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "y" => Spec.map (CommRingCat.ofHom φ)
local notation "M" => F.inc ≫ p
local notation "N" => F.projection d ≫ F.inc ≫ p
local notation "G" => fibreMap (y) (F.projection d) (p := (N)) (r := (M)) rfl
local notation "H" => RelativeP1.polynomialChart ℂ K (σ)
local notation "α" => ConicContraction.conicChange ℂ R (ρ) K φ (σ) rfl

local notation "H₀" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "H₁" => BaseChange.polynomialChart ℂ K (σ) true
local notation "I" => ProjectiveLineInfinity.embedding K

variable [IsSeparated p] (D : Patch F.inc F.away.ι (F.projection d))
local notation "q" => D.down ≫ p
local notation "f" => fibreMap (y) D.down (p := (q)) (r := p) rfl

omit [Algebra ℂ R] [IsSeparated p] in
def smooth (F : EtaleAxis p s) : SmoothSectionNeighbourhood p s where
  U := F.src
  j := F.inc
  sectionLift := F.lift
  factor := F.fac
  smooth := by
    have ht : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
        (MvPolynomial.uniqueAlgEquiv R (Fin 1))
    have : SmoothOfRelativeDimension 1 (axis R) := by
      apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
      exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr ht)
    have := SmoothOfRelativeDimension.smooth 1 (axis R)
    rw [← F.base]
    infer_instance


theorem inside :
    D.inside ≫ q = F.toConic d ≫ ground d := by
  rw [← Category.assoc, F.down_inside, Category.assoc]
  exact (F.conic_base d).symm

theorem outside :
    D.outside ≫ q = F.away.ι ≫ p := by rw [← Category.assoc, F.down_outside]

theorem flat [Flat p] : Flat (q) := by
  have : Flat (ground d) :=
    MorphismProperty.pullback_snd _ _ (ProjectiveSmoothing.structureMorphism_flat ℂ)
  apply IsZariskiLocalAtSource.of_openCover (P := @Flat)
    (pairCover D.inside D.outside (D.covers F.cover))
  intro i
  change Bool at i
  cases i
  · change Flat (D.inside ≫ q)
    rw [F.inside]
    infer_instance
  change Flat (D.outside ≫ q)
  rw [F.outside]
  infer_instance

theorem lfp [LocallyOfFinitePresentation p] : LocallyOfFinitePresentation (q) := by
  have := ProjectiveSmoothing.structureMorphism_proper ℂ
  have : LocallyOfFinitePresentation (ground d) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation)
    (pairCover D.inside D.outside (D.covers F.cover))
  intro i
  change Bool at i
  cases i
  · change LocallyOfFinitePresentation (D.inside ≫ q)
    rw [F.inside]
    infer_instance
  change LocallyOfFinitePresentation (D.outside ≫ q)
  rw [F.outside]
  infer_instance

theorem nodal [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p) :
    HasActualNodalFieldFibres (q) := by
  have := F.lfp d D
  apply actualNodalFieldFibres_of_pointwiseEtaleCharts
  intro x
  rcases D.covers F.cover x with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · refine ⟨_, D.inside, z, rfl, inferInstance, ?_⟩
    rw [F.inside]
    intro L _ t
    exact actualNodalFieldFibres_precompEtale (ground d) (F.toConic d)
      (ConicContraction.conic_nodal ℂ R (ρ)) t
  refine ⟨_, D.outside, z, rfl, inferInstance, ?_⟩
  rw [F.outside]
  intro L _ t
  exact actualNodalFieldFibres_precompEtale p F.away.ι hp t

theorem reduction [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p) :
    GeometricallyReduced (q) := by
  have := F.lfp d D
  exact geometricallyReduced_of_actualNodalFieldFibres _ (F.nodal d D hp)

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
