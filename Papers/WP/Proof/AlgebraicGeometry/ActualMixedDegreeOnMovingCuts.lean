import Papers.WP.Proof.AlgebraicGeometry.ActualMixedTopDegreeFromPowers
import Papers.WP.Proof.AlgebraicGeometry.ActualProjMovingSaturatedCartierFlagCommonDegree

/-! The generic rank of a proper cover compares all mixed top degrees once
the separate pure powers are realized by moving cuts. Different pencil
members may use different projective embeddings and clearing factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K] {X Y : Scheme.{0}}
  (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]

private theorem inverseImage_degree {U P Z : Scheme.{0}}
    (j : U ⟶ Y) [IsOpenImmersion j] (v : P ⟶ X) (q : P ⟶ U)
    (H : IsPullback q v j f) [IsFinite q] [Flat q]
    (r : ℕ) (hr : ∀ u, q.finrank u = r)
    (i : Z ⟶ Y) [IsClosedImmersion i] [IsFinite (i ≫ p)]
    [IsFinite (pullback.fst f i ≫ f ≫ p)] (hi : Set.range i ⊆ Set.range j) :
    letI : IsClosedImmersion (pullback.fst f i) :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
    actualProperCycleDegree (f ≫ p)
        (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
      (r : ℤ) * actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  let k := IsOpenImmersion.lift j i hi
  have hk : k ≫ j = i := IsOpenImmersion.lift_fac j i hi
  have outer : IsPullback (pullback.fst f i) (pullback.snd f i) f (k ≫ j) := by
    rw [hk]
    exact IsPullback.of_hasPullback f i
  have hc := outer.of_right' H.flip
  let : IsFinite (pullback.snd f i) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hc inferInstance
  let : Flat (pullback.snd f i) :=
    MorphismProperty.of_isPullback (P := @Flat) hc inferInstance
  have hd (z : Z) : (pullback.snd f i).finrank z = r :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hc z).trans (hr (k z))
  have h := actualFiniteClosedSubschemeCycle_pullback_pushforward_on_cut i p f r hd
  rw [← actualProperCycleDegree_pushforward f p, h, map_zsmul, zsmul_eq_mul, Int.cast_id]

variable {F A B : Type*} [Field F] [CharZero F] [CommRing A] [Algebra F A]
  [CommRing B] [Algebra F B]

/-- One positive degree works for every pencil on the original base. Only
the individual powers must be represented on both models by a finite cut
and its literal inverse image, with the same scalar for that member. -/
theorem exists_actualMixedDegreeOnMovingCuts [IsIntegral Y] [IsLocallyNoetherian Y]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    (I : A →ₗ[F] F) (J : B →ₗ[F] F) (pull : A →ₐ[F] B) :
    ∃ r : ℕ, 0 < r ∧ ∀ (x y : A) (n : ℕ),
      (∀ (l : Fin (n + 1)) (W : Y.Opens), genericPoint Y ∈ W →
        ∃ (Z : Scheme.{0}) (i : Z ⟶ Y) (a : F)
          (hc : IsClosedImmersion i) (hf : IsFinite (i ≫ p))
          (hs : IsFinite (pullback.fst f i ≫ f ≫ p)),
          letI : IsClosedImmersion i := hc
          letI : IsFinite (i ≫ p) := hf
          letI : IsFinite (pullback.fst f i ≫ f ≫ p) := hs
          letI : IsClosedImmersion (pullback.fst f i) :=
            MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
          Set.range i ⊆ (W : Set Y) ∧
          I (((l.val : F) • x + y) ^ n) =
            a * (actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) : F) ∧
          J (pull (((l.val : F) • x + y) ^ n)) =
            a * (actualProperCycleDegree (f ≫ p)
              (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) : F)) →
      ∀ k, k ≤ n → J (pull x ^ k * pull y ^ (n - k)) =
        (r : F) * I (x ^ k * y ^ (n - k)) := by
  obtain ⟨U, P, j, v, q, r, _, hj, hg, H, hq, hflat, hr, hd⟩ :=
    exists_actualProperGenericFiniteFlatOpen f h hne
  let : IsOpenImmersion j := hj
  let : IsFinite q := hq
  let : Flat q := hflat
  refine ⟨r, hr, ?_⟩
  intro x y n hcut
  let t : Fin (n + 1) → F := fun l => (l.val : F)
  have ht : Function.Injective t := fun _ _ he => Fin.ext (Nat.cast_injective (R := F) he)
  refine actualMixedTopDegree_of_pencil I J pull x y n (r : F) t ht (by simp) ?_
  intro l
  have hw : genericPoint Y ∈ (j.opensRange : Set Y) := by rwa [Scheme.Hom.coe_opensRange]
  obtain ⟨Z, i, a, hcl, hfin, hsource, hi, hI, hJ⟩ := hcut l j.opensRange hw
  rw [Scheme.Hom.coe_opensRange] at hi
  let : IsClosedImmersion i := hcl
  let : IsFinite (i ≫ p) := hfin
  let : IsFinite (pullback.fst f i ≫ f ≫ p) := hsource
  dsimp only [t]
  rw [hJ, hI, inverseImage_degree f p j v q H r hd i hi, Int.cast_mul, Int.cast_natCast,
    mul_left_comm]

end WP.NefFoundations
