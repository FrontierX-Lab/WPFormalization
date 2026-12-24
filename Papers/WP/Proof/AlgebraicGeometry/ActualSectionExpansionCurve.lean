import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalPointedPrestable

/-! Expand any section of a pointed prestable curve, even at singular points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A section need not be in the smooth locus and need not be one of the old marks. -/
structure SectionExpansion (S : Scheme.{0}) (g n : ℕ) where
  F : PointedPrestableFamily S g n
  point : S ⟶ F.curve
  section_eq : point ≫ F.projection = 𝟙 S

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)

instance closed : IsClosedImmersion D.point := by
  let _ := D.F.proper
  let _ : IsClosedImmersion (D.point ≫ D.F.projection) := by rw [D.section_eq]; infer_instance
  exact IsClosedImmersion.of_comp D.point D.F.projection

theorem nodal (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    AtWorstNodal (pullback.snd D.F.projection y) := (D.F.geometricFibres K y).nodal

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected

variable [IsLocallyNoetherian S] [S.IsSeparated]

local instance originalNoeth : IsLocallyNoetherian D.F.curve :=
  LocallyOfFiniteType.isLocallyNoetherian D.F.projection

local instance originalSeparated : D.F.curve.IsSeparated := by
  constructor
  have h : IsSeparated (D.F.projection ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h

abbrev src : Scheme.{0} := actualMarkedIdealDualRelativeProj D.point
abbrev down : D.src ⟶ D.F.curve := actualMarkedIdealDualRelativeProj_toBase D.point
abbrev projection : D.src ⟶ S := D.down ≫ D.F.projection

instance properDown : IsProper D.down :=
  actualMarkedIdealDualRelativeProj_toBase_isProper D.point

instance proper : IsProper D.projection :=
  inferInstanceAs (IsProper (D.down ≫ D.F.projection))

instance flat : Flat D.projection :=
  actualNodalSectionProj_flat _ _ D.section_eq D.nodal

instance lfp : LocallyOfFinitePresentation D.projection := by
  let _ := D.proper
  infer_instance

instance reduced : GeometricallyReduced D.projection :=
  actualNodalSectionProj_geometricallyReduced _ _ D.section_eq D.nodal

instance onto : Surjective D.down := by
  have hDim (x : S) : topologicalKrullDim ↥(D.F.projection.fiber x) = 1 :=
    (D.F.geometricFibres (S.residueField x) (S.fromSpecResidueField x)).dimension
  exact actualCurveSectionProj_surjective _ _ D.section_eq hDim

instance connectedDown : GeometricallyConnected D.down := by
  let _ : Surjective (actualIdealDualRelativeProj_toBase D.point.ker) := D.onto
  exact actualIdealDualRelativeProj_geometricallyConnected_of_surjective _

instance connected : GeometricallyConnected D.projection :=
  actualGeometricallyConnected_comp_of_universallyClosed D.down D.F.projection

theorem nodal_fibre (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S) :
    AtWorstNodal (pullback.snd D.projection t) :=
  actualNodalSectionProj_atWorstNodal _ _ D.section_eq D.nodal K t

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
