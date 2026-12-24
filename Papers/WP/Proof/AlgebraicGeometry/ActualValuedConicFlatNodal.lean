import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedGenericIdentification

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

open Prestable
variable {p : S ⟶ Spec (CommRingCat.of R)} {s : Spec (CommRingCat.of R) ⟶ S}

def AxisChart.smooth (F : AxisChart p s) : SmoothSectionNeighbourhood p s where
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

open AxisChart
variable [Algebra ℂ R]

abbrev ground (d : R) := BaseChange.structureMorphism ℂ R (parameter d)

/-- Each point belongs to a chart isomorphic to an open of the standard
projective conic smoothing, with nonzero smoothing parameter. -/
def Charts (p : S ⟶ B) : Prop :=
  ∀ x : S, ∃ (T : Scheme.{0}) (j : T ⟶ S) (z : T) (d : R) (v : T ⟶ conic d),
    j z = x ∧ d ≠ 0 ∧ IsOpenImmersion j ∧ IsOpenImmersion v ∧ j ≫ p = v ≫ ground d

variable {f : Y ⟶ S}

theorem Chain.charts (h : Chain p f) (hc : Charts p) : Charts (f ≫ p) := by
  induction h with
  | refl => rwa [Category.id_comp]
  | @step S T q _ s F d hd _ D g _ ih =>
    rw [Category.assoc]
    apply ih
    intro x
    rcases D.covers F.cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨_, D.inside, y, d, F.toConic d, rfl, hd, inferInstance, inferInstance, ?_⟩
      rw [← Category.assoc, F.down_inside, Category.assoc]
      exact (F.conic_base d).symm
    obtain ⟨U, j, z, e, v, hz, he, hj, hv, hu⟩ := hc (F.away.ι y)
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback F.away.ι j) y z hz.symm
    refine ⟨_, pullback.fst F.away.ι j ≫ D.outside, w, e, pullback.snd _ _ ≫ v,
      by rw [Scheme.Hom.comp_apply, hw], he, inferInstance, inferInstance, ?_⟩
    rw [Category.assoc, ← Category.assoc D.outside, F.down_outside, ← Category.assoc,
      pullback.condition, Category.assoc, hu, Category.assoc]

theorem Charts.properties (hc : Charts p) :
    Flat p ∧ LocallyOfFinitePresentation p ∧ HasActualNodalFieldFibres p ∧
      GeometricallyReduced p := by
  choose T j z d v hx hd hj hv he using hc
  let C : S.OpenCover := Scheme.Cover.mkOfCovers S T j (fun x => ⟨x, z x, hx x⟩) hj
  have hp := ProjectiveSmoothing.structureMorphism_proper ℂ
  have hf := ProjectiveSmoothing.structureMorphism_flat ℂ
  have flat : Flat p := by
    apply IsZariskiLocalAtSource.of_openCover (P := @Flat) C
    intro i
    change S at i
    have : Flat (ground (d i)) := MorphismProperty.pullback_snd _ _ hf
    change Flat (j i ≫ p)
    rw [he]
    infer_instance
  have lfp : LocallyOfFinitePresentation p := by
    apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) C
    intro i
    change S at i
    have : LocallyOfFinitePresentation (ground (d i)) :=
      MorphismProperty.pullback_snd _ _ inferInstance
    change LocallyOfFinitePresentation (j i ≫ p)
    rw [he]
    infer_instance
  have hn : HasActualNodalFieldFibres p := by
    apply actualNodalFieldFibres_of_pointwiseEtaleCharts
    intro x
    refine ⟨T x, j x, z x, hx x, inferInstance, ?_⟩
    rw [he]
    intro L _ y
    exact actualNodalFieldFibres_precompEtale (ground (d x)) (v x)
      (ConicContraction.conic_nodal ℂ R (parameter (d x))) y
  exact ⟨flat, lfp, hn, geometricallyReduced_of_actualNodalFieldFibres p hn⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree
