import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAtlasChern
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTensorSmoothFactor

/-! Recover the smooth retained determinant from the new determinant and the marked line. -/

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

def PresentsPair : Prop :=
  ∀ (a : A) (u : E) (hu : u ∈ C.overlap a),
    let i := C.source a
    let j := C.target a
    let p := (P i).point ⟨u, C.overlapSub a hu⟩
    let q := (P j).point ⟨C.arrow a u, C.mapsTo a hu⟩
    ∃ e : cartesianStableFamily (F i) p ≅ cartesianStableFamily (F j) q,
      L.changeFrame a u = (((x i).read p).transition ((x j).read q) e).val ∧
      N.changeFrame a u =
        (γ).hom (markedCotangentTransition e.hom (Fin.last n) (r i) (r j)).val

variable (hr : 2 < 2 * g + n) (H : PresentsPair P F r x L N)

include H hr in
theorem retainedAtlas :
    ∃ M : OpenComplexLineFrames C, Presents P F h r x y L M N := by
  classical
  let m : A → E → ℂ := fun a u =>
    if hu : u ∈ C.overlap a then
      let i := C.source a
      let j := C.target a
      let p := (P i).point ⟨u, C.overlapSub a hu⟩
      let q := (P j).point ⟨C.arrow a u, C.mapsTo a hu⟩
      (((y i).read p).transition ((y j).read q)
        (oldIso (stableTest (h i) p) (stableTest (h j) q) (H a u hu).choose)).val
    else 0
  let v := fun i => complexRegularValue (P i).point (comparisonSection (h i) (r i) hr
    (x i) (y i)).val
  have hs : ∀ i, ContDiffOn ℝ ∞ (v i) (C.chart i) := fun i => (P i).regular _
  have hn : ∀ i u, u ∈ C.chart i → v i u ≠ 0 := fun i _ hi =>
    (P i).unit_ne_zero (comparisonSection (h i) (r i) hr (x i) (y i)) hi
  have he : ∀ a u, u ∈ C.overlap a → L.changeFrame a u * v (C.source a) u =
      m a u * N.changeFrame a u * v (C.target a) (C.arrow a u) := by
    intro a u hu
    unfold v
    rw [complexRegularValue_on _ _ (C.overlapSub a hu),
      complexRegularValue_on _ _ (C.mapsTo a hu)]
    refine (congrArg (· * _) (H a u hu).choose_spec.1).trans ?_
    refine Eq.trans ?_ (congrArg (· * _) (congrArg (m a u * ·) (H a u hu).choose_spec.2.symm))
    unfold m
    rw [dite_eq_left hu]
    exact complexComparison (h _) (h _) _ _ (H a u hu).choose (r _) (r _) hr
      (x _) (y _) (x _) (y _)
  obtain ⟨M,hM,_⟩ := smoothFactor L N m v hs hn he
  refine ⟨M, ?_⟩
  intro a u hu
  refine ⟨(H a u hu).choose,(H a u hu).choose_spec.1,?_,(H a u hu).choose_spec.2⟩
  rw [hM]
  exact dite_eq_left hu

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
