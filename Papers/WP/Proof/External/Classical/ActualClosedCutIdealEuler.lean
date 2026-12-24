import Papers.WP.Proof.External.Classical.ActualPointCutRestrictionSequence

/-!
# Euler change for the actual ideal of a closed subscheme

The restriction on structure sheaves is locally onto by affine closed
immersion. Its genuine ideal kernel therefore supplies the sequence
needed by the curve and surface arguments.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry

namespace WP.NefFoundations.NativeCuts

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

/-- Every closed immersion gives the literal ideal restriction sequence
in the abelian category of modules on its original ambient scheme. -/
theorem closed_ideal_sequence {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] :
    RestrictionSequence (ideal i) (unit X) ((Scheme.Modules.pushforward i).obj (unit Z)) := by
  let U := SheafOfModules.toSheaf X.ringCatSheaf
  have e : Epi (evaluation i) := by
    apply Functor.epi_of_epi_map U
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (U.map (evaluation i))).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro V t x hx
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
    refine ⟨W, hWV, ?_, hxW⟩
    exact i.app_surjective W hW _
  refine ⟨inclusion i, evaluation i, inclusion_evaluation i, ?_⟩
  exact { exact := ShortComplex.exact_kernel (evaluation i) }

/-- For a closed immersion into a surface the original structure sequence
gives all the connecting maps used in the surface restriction argument. -/
theorem closed_ideal_surface {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (ha : SurfaceFinite q (ideal i)) (hb : SurfaceFinite q (unit X))
    (hc : CurveFinite q ((Scheme.Modules.pushforward i).obj (unit Z))) :
    SurfaceCutExact ha.terms hb.terms hc.terms :=
  (closed_ideal_sequence i).surface ha hb hc

/-- On a curve, cutting by a finite scheme changes the Euler characteristic
by its proper cycle degree, including all local multiplicities. -/
theorem closed_ideal_euler [IsProper q] (C : SurfacePointCut q)
    (ha : CurveFinite q (ideal C.i)) (hb : CurveFinite q (unit X)) :
    hb.terms.euler = ha.terms.euler + (actualProperCycleDegree q C.cycle : ℝ) := by
  let : IsClosedImmersion C.i := C.closed
  rw [C.degree_eq, Int.cast_natCast]
  exact ((closed_ideal_sequence C.i).point (C := C) ha hb).euler

end WP.NefFoundations.NativeCuts
