import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRegularMarkedComplexPoints
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernFrameIso

/-! Identify each of the three actual lines by its own geometric transition coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.Cohomology
open scoped ContDiff

namespace Fresh

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E}
    {g n : ℕ} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, Algebra ℂ (R i)]
    (P : ∀ i, ComplexPointChart (Spec.algebraMap ℂ (R i)) (C.chart i))
    (F : ∀ i, StableMarkedCurveFamily (Spec (CommRingCat.of (R i))) g (n + 1))
    (h : ∀ i, HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb (F i)))
    (r : ∀ i, unit (Spec (CommRingCat.of (R i))) ≅ markedCotangent (F i) (Fin.last n))
    (x : ∀ i, TripleFrame (F i)) (y : ∀ i, TripleFrame (old (F i) (h i)))
    (L M N : OpenComplexLineFrames C)

local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

def Presents : Prop :=
  ∀ (a : A) (u : E) (hu : u ∈ C.overlap a),
    let i := C.source a
    let j := C.target a
    let p := (P i).point ⟨u, C.overlapSub a hu⟩
    let q := (P j).point ⟨C.arrow a u, C.mapsTo a hu⟩
    ∃ e : cartesianStableFamily (F i) p ≅ cartesianStableFamily (F j) q,
      L.changeFrame a u = (((x i).read p).transition ((x j).read q) e).val ∧
      M.changeFrame a u = (((y i).read p).transition ((y j).read q)
        (oldIso (stableTest (h i) p) (stableTest (h j) q) e)).val ∧
      N.changeFrame a u =
        (γ).hom (markedCotangentTransition e.hom (Fin.last n) (r i) (r j)).val

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
