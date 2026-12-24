import Papers.WP.Proof.External.Classical.ActualPrimeChartFiniteTests

/-! Simultaneous prime equations and avoidance of finitely many point tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}

/-- A ring-theoretic condition on a set of functions. Through each allowed
function some direction gives a prime principal ideal for all but finitely
many ground parameters. -/
def AffinePrimeDirections {R : Type} [CommRing R] (j : K →+* R) (G : Set R) : Prop :=
  ∀ c ∈ G, ∃ f ∈ G, {a : K | ¬ (Ideal.span {c + f * j a}).IsPrime}.Finite

variable {L : W.Modules} {U : W.Opens}

/-- On the chosen chart the pencil gives the actual affine functions in the test. -/
theorem inverseChartRatio_pencil (q : W ⟶ Spec (CommRingCat.of K))
    (e : L.over U ≅ (unit W).over U) (s t : L ⟶ unit W) (a : K) :
    inverseChartRatio e (sectionPencil q s t a) =
      inverseChartRatio e s + inverseChartRatio e t * affineGroundConstants q U a := by
  let z := (actualOpenFrameSections e le_rfl).symm 1
  change inverseChartRatio e s +
    (show Γ(W, U) from
      Scheme.Modules.Hom.app (groundMultiplier q a) U (Scheme.Modules.Hom.app t U z)) = _
  rw [groundMultiplier_apply]
  rfl

variable [Infinite K]

/-- Vary the already moving section by one scalar. The finitely many
parameters violating the prime criterion or a point test can be discarded together. -/
theorem AffinePrimeDirections.avoiding (e : L.over U ≅ (unit W).over U)
    (h : AffinePrimeDirections (affineGroundConstants q U).hom (Set.range (inverseChartRatio e)))
    (hg : DualGenerated L) {S : Set W} (hs : S.Finite) :
    ∃ s : L ⟶ unit W, (∀ x ∈ S, DualSectionNonzeroAt s x) ∧ (sectionImage s U).IsPrime := by
  obtain ⟨s, hv⟩ := hg.avoid (q := q) hs
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h _ (Set.mem_range_self s)
  let D (x : W) := {a : K | ¬ DualSectionNonzeroAt (sectionPencil q s t a) x}
  have hd : (⋃ x ∈ S, D x).Finite :=
    hs.biUnion (fun x hx => (sectionPencil_bad_parameters q s t x (.inl (hv x hx))).finite)
  obtain ⟨a, ha⟩ := (hd.union ht).exists_notMem
  refine ⟨sectionPencil q s t a, ?_, ?_⟩
  · intro x hx
    by_contra h'
    exact ha (.inl (Set.mem_biUnion hx (show a ∈ D x from h')))
  rw [sectionImage_eq_ratio _ e, inverseChartRatio_pencil]
  exact not_not.mp fun h' => ha (.inr h')

end WP.NefFoundations
