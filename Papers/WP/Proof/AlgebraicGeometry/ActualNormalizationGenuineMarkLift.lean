import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints

/-! A rational ordered mark of an original proper field curve lifts
through its actual finite surjective normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A rational point of the genuine original target of a finite
surjective scheme map lifts to an actual rational point of its source
through the original morphism. -/
theorem actualFiniteSurjective_lift_fieldPoint {K : Type} [Field K] [IsAlgClosed K]
    {N X : Scheme.{0}} (f : N ⟶ X) [IsFinite f] [Surjective f]
    (s : Spec (CommRingCat.of K) ⟶ X) :
    ∃ v : Spec (CommRingCat.of K) ⟶ N, v ≫ f = s := by
  let d := Spec (CommRingCat.of K)
  let p := pullback.snd f s
  let _ : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f s))
  let x := IsLocalRing.closedPoint K
  have hD : Set.univ = ({x} : Set ↥d) := by
    have : Subsingleton ↥d :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    ext a
    exact ⟨fun _ ↦ Subsingleton.elim a x, fun _ ↦ trivial⟩
  let _ : Finite ↥(pullback f s) := by
    have h := p.finite_preimage_singleton x
    rwa [← hD, Set.preimage_univ, Set.finite_univ_iff] at h
  obtain ⟨n, hn⟩ := f.surjective (s x)
  obtain ⟨z, _, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f s) n x hn
  let a := finiteReducedScheme_rationalPoint p z
  refine ⟨a ≫ pullback.fst f s, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    finiteReducedScheme_rationalPoint_ground, Category.id_comp]

/-- All ordered rational points of the actual original field curve
lift individually to its genuine normalized component coproduct. -/
theorem actualReducedCurveComponentNormalization_lift_marks
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    {n m : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) :
    ∃ t : Fin m → (Spec (CommRingCat.of K) ⟶ actualReducedCurveComponentNormalization e),
      ∀ k, t k ≫ actualReducedCurveComponentNormalizationMap e = s k := by
  let f := actualReducedCurveComponentNormalizationMap e
  let _ : IsFinite f := actualReducedCurveComponentNormalizationMap_finite e q
  let _ : Surjective f := actualReducedCurveComponentNormalizationMap_surjective e q
  exact ⟨fun k ↦ (actualFiniteSurjective_lift_fieldPoint f (s k)).choose,
    fun k ↦ (actualFiniteSurjective_lift_fieldPoint f (s k)).choose_spec⟩

end WP.AlgebraicGeometry.MarkedCurves
