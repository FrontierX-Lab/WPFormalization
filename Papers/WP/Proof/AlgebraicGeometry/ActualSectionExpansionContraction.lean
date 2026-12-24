import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionMark
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalMarkedStability
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionDescent

/-! Fibre geometry of the contraction of a new marked section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open Topology WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ S)

abbrev con := actualContractionBaseChange D.down D.F.projection t
abbrev old := actualContractionOriginalFieldMark D.F.projection D.point D.section_eq t
abbrev added := actualContractionOriginalFieldMark D.projection D.mark D.mark_section t
abbrev original := pullback.snd D.F.projection t
abbrev expanded := pullback.snd D.projection t

local notation "o" => IsLocalRing.closedPoint K

instance proper_fibre : IsProper (D.con t) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (actualContractionBaseChange_isPullback D.down D.F.projection t) D.properDown

theorem quotient : IsQuotientMap (D.con t) := by
  let _ : Surjective (D.con t) := MorphismProperty.of_isPullback (P := @Surjective)
    (actualContractionBaseChange_isPullback D.down D.F.projection t) D.onto
  exact (D.con t).isClosedMap.isQuotientMap (D.con t).continuous (D.con t).surjective

theorem app_iso (U : (pullback D.F.projection t).Opens) : IsIso ((D.con t).app U) := by
  let _ : Surjective (actualIdealDualRelativeProj_toBase D.point.ker) := D.onto
  have H := actualNodalSectionProj_contraction_affineEtaleCover _ _ D.section_eq D.nodal
  apply actualContraction_app_isIso_of_acyclicCover (D.con t) _ U
  intro x
  exact exists_actualContractionAcyclicAffineOpen_at (D.con t) (D.original t)
    (actualContractionFibre_affineEtaleAcyclicCover t H) x

theorem section_chart :
    ActualMarkedContractionChartAt D.F.projection D.point D.mark (t o) :=
  actualMarkedContraction_chartAt _ _ D.section_eq _ D.contracts D.nodal D.line D.restrict (t o)

theorem con_mark : D.added t ≫ D.con t = D.old t := by
  have h₀ : D.old t ≫ pullback.fst D.F.projection t = t ≫ D.point := pullback.lift_fst _ _ _
  have h₁ : D.added t ≫ pullback.fst D.projection t = t ≫ D.mark := pullback.lift_fst _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, actualContractionBaseChange_fst, ← Category.assoc (D.added t),
      h₁, Category.assoc, D.contracts, h₀]
  · rw [Category.assoc, actualContractionBaseChange_snd]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

theorem off_inj : Set.InjOn (D.con t) ((D.con t) ⁻¹' {D.old t o})ᶜ := by
  intro x hx y _ h
  exact actualIdealDualContraction_fibre_eq_off_support D.point.ker D.F.projection t x y h
    (fun hu => hx ((actualContractionOriginalFieldMark_mem_support_iff _ _ D.section_eq t
      (D.con t x)).mp hu))

theorem off_iso :
    IsIso (D.con t ∣_ actualContractionOldMarkComplement (D.original t) (D.old t)
      (pullback.lift_snd _ _ _)) := by
  have hU : pullback.fst D.F.projection t ⁻¹ᵁ markingSupportComplement D.point.ker =
      actualContractionOldMarkComplement (D.original t) (D.old t) (pullback.lift_snd _ _ _) := by
    ext x
    change (pullback.fst D.F.projection t x ∉ (D.point.ker.support : Set D.F.curve)) ↔
      x ∉ Set.range (D.old t)
    rw [actualContractionOriginalFieldMark_mem_support_iff _ _ D.section_eq t x,
      Set.range_eq_singleton (fun y => congrArg (D.old t) (Subsingleton.elim y o))]
    rfl
  rw [← hU]
  exact actualIdealDualContraction_fieldComplement_isIso _ _ _

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
