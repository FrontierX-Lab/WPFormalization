import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGenericBase

/-! The generic localization of each nonempty affine chart is an open of the original source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped TensorProduct nonZeroDivisors
open IsLocalRing StableBranchCover WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents

variable {S N X Y T U : Scheme.{0}}

theorem open_pullback_lift {i : X ⟶ N} {q : X ⟶ Y} {p : N ⟶ S} {e : Y ⟶ S}
    (h : IsPullback i q p e) (w : T ⟶ N) [IsOpenImmersion w]
    {a : U ⟶ T} {b : U ⟶ Y} (h' : IsPullback a b (w ≫ p) e) :
    ∃ u : U ⟶ X, IsOpenImmersion u ∧ u ≫ i = a ≫ w ∧ u ≫ q = b := by
  let u := h.lift (a ≫ w) b ((Category.assoc _ _ _).trans h'.w)
  have h₁ : u ≫ i = a ≫ w := h.lift_fst _ _ _
  have h₂ : u ≫ q = b := h.lift_snd _ _ _
  have hs : IsPullback a u w i := by
    refine IsPullback.of_bot ?_ h₁.symm h
    rwa [h₂]
  exact ⟨u, MorphismProperty.of_isPullback hs inferInstance, h₁, h₂⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A B] [Algebra A L]
    [Algebra R A] [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) L]
    [Algebra R B] [IsScalarTower R A B]

theorem generic_dedekind [IsAlgClosed K] [IsIntegral X]
    {i : X ⟶ N} {q : X ⟶ Spec (CommRingCat.of K)}
    {p : N ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType q] (h : IsPullback i q p (Spec.algebraMap R K))
    (hs : ∀ z, SmoothAt q z) (hd : topologicalKrullDim X ≤ 1)
    (w : Spec (CommRingCat.of B) ⟶ N) [IsOpenImmersion w]
    (hw : w ≫ p = Spec.algebraMap R B) [Surjective (Spec.algebraMap A B)]
    [Nontrivial L] : IsDedekindDomain (L ⊗[A] B) := by
  obtain ⟨a, ha⟩ := generic_affine (R := R) (K := K) (A := A) (B := B) (L := L)
  rw [← hw] at ha
  obtain ⟨u, hu, _, _⟩ := open_pullback_lift h w ha
  have : Surjective (Spec.algebraMap L (L ⊗[A] B)) :=
    MorphismProperty.of_isPullback (tensor_square (A := A) (B := B) (L := L)) inferInstance
  have : Nonempty ↥(Spec (CommRingCat.of (L ⊗[A] B))) := by
    obtain ⟨z, _⟩ := (Spec.algebraMap L (L ⊗[A] B)).surjective
      (Classical.choice (inferInstance : Nonempty (PrimeSpectrum L)))
    exact ⟨z⟩
  exact open_curve_dedekind q hs hd u

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
