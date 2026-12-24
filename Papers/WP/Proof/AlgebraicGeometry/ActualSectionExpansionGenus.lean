import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Native cohomology and genus of the section expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

variable {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

theorem hOne :
    Nonempty (nativeStructureCohomology (pullback.snd D.F.projection y) 1 ≃ₗ[K]
      nativeStructureCohomology (pullback.snd D.projection y) 1) := by
  refine ⟨?_⟩
  let _ : Surjective (actualIdealDualRelativeProj_toBase D.point.ker) := D.onto
  have H := actualNodalSectionProj_contraction_affineEtaleCover _ _ D.section_eq D.nodal
  let j := actualContractionBaseChange D.down D.F.projection y
  let _ : IsProper j := MorphismProperty.of_isPullback (P := @IsProper)
    (actualContractionBaseChange_isPullback D.down D.F.projection y) D.properDown
  let e := actualContractionNativeH1Equiv j (pullback.snd D.F.projection y)
    (actualContractionFibre_affineEtaleAcyclicCover y H)
  have he : j ≫ pullback.snd D.F.projection y = pullback.snd D.projection y :=
    actualContractionBaseChange_snd _ _ _
  exact Eq.mp (congrArg (fun q : pullback D.projection y ⟶ Spec (CommRingCat.of K) =>
    nativeAffineStructureCohomology (pullback.snd D.F.projection y) 1 ≃ₗ[K]
      nativeAffineStructureCohomology q 1) he) e

theorem fibre : PrestableFieldFibre (pullback.snd D.projection y) g := by
  let _ : ConnectedSpace ↥(pullback D.projection y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (.of_hasPullback _ _)
  let _ : IsReduced (pullback D.projection y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (.of_hasPullback _ _)
  let t := pullback.lift (y ≫ D.mark) (𝟙 _) (by
    rw [Category.assoc, D.mark_section, Category.comp_id, Category.id_comp] :
      (y ≫ D.mark) ≫ D.projection = 𝟙 _ ≫ y)
  let _ := (D.F.geometricFibres K y).finiteH1
  exact {
    proper := inferInstance
    dimension := actualProperNodalFieldFibre_dimension_eq_one D.projection D.nodal_fibre y
    constants := actualProperReducedConnected_constants _ t (pullback.lift_snd _ _ _)
    finiteH1 := Module.Finite.of_surjective (D.hOne y).some.toLinearMap (D.hOne y).some.surjective
    genus := (D.hOne y).some.finrank_eq.symm.trans (D.F.geometricFibres K y).genus
    nodal := D.nodal_fibre K y }

def single : PointedPrestableFamily S g 1 where
  curve := D.src
  projection := D.projection
  proper := D.proper
  flat := D.flat
  lfp := D.lfp
  connected := D.connected
  reduced := D.reduced
  geometricFibres _ _ t := D.fibre t
  marks _ := D.mark
  section_eq _ := D.mark_section
  disjoint _ _ h := (h (Subsingleton.elim _ _)).elim
  smoothMarks _ := D.smooth

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
