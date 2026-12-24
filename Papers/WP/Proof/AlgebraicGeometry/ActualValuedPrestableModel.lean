import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedModelCohomology

/-! Separating marked sections over valuation rings. -/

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

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

open WP.Geometry.Prestable

namespace Model

variable {I K : Type} [Algebra ℂ R] {x : I → R} {ρ : ℂ[X] →+* R} (D : Model ρ x)
    [Field K]

theorem constants (y : Spec (CommRingCat.of K) ⟶ B) :
    Function.Bijective (GroundSections.constants (pullback.snd D.projection y)) := by
  have := (D.cohomology y).1
  exact ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso _).inv ≫ (pullback.snd D.projection y).appTop)

theorem nonempty (y : Spec (CommRingCat.of K) ⟶ B) : Nonempty ↥(pullback D.projection y) := by
  let e := pullback.lift (y ≫ D.marks none) (𝟙 _) (by
    rw [Category.assoc, D.section_eq, Category.comp_id, Category.id_comp] :
      (y ≫ D.marks none) ≫ D.projection = 𝟙 _ ≫ y)
  exact ⟨e (IsLocalRing.closedPoint K)⟩

instance connected : GeometricallyConnected D.projection := by
  constructor
  intro M _ y Z f g e
  have := D.nonempty y
  have : ConnectedSpace ↥(pullback D.projection y) :=
    actualFieldScheme_connected_of_groundConstants_surjective _ (D.constants y).surjective
  exact e.isoPullback.hom.homeomorph.connectedSpace_iff.mpr this

variable [Nontrivial R]

/-- The separated rational model has genus zero on each geometric fibre. -/
theorem fibre (y : Spec (CommRingCat.of K) ⟶ B) :
    PrestableFieldFibre (pullback.snd D.projection y) 0 where
  proper := inferInstance
  dimension := by
    have := D.nonempty y
    exact actualProperNodalFieldFibre_dimension_eq_one _ D.nodal y
  constants := D.constants y
  finiteH1 := by
    have : Subsingleton (nativeStructureCohomology (pullback.snd D.projection y) 1) :=
      (D.cohomology y).2
    refine ⟨⟨∅, ?_⟩⟩
    ext z
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Submodule.mem_top,
      iff_true]
    exact Subsingleton.elim z 0
  genus := by
    have : Subsingleton (nativeStructureCohomology (pullback.snd D.projection y) 1) :=
      (D.cohomology y).2
    exact Module.finrank_zero_of_subsingleton
  nodal := D.nodal K y

/-- The marked model is an actual prestable family, with any chosen ordering
of distinct labels and the literal extended sections. -/
def prestable {n : ℕ} (ι : Fin n ↪ Option I) : PointedPrestableFamily (B) 0 n where
  curve := D.src
  projection := D.projection
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := D.connected
  reduced := inferInstance
  geometricFibres _ _ y := D.fibre y
  marks i := D.marks (ι i)
  section_eq i := D.section_eq (ι i)
  disjoint _ _ h := D.distinct (ι.injective.ne h)
  smoothMarks i := D.smooth (ι i)

end Model

end WP.AlgebraicGeometry.MarkedCurves.SepTree
