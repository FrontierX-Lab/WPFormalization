import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedArtinDetection
import Papers.WP.Proof.AlgebraicGeometry.StableFamilyBaseChangeCoherence

/-! Any failure of geometric detection is witnessed by a marked automorphism
over an Artinian test scheme whose reduction by a socle ideal is trivial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} {F G : StableMarkedCurveFamily S g n}

private theorem restrictTwice (a b : F ⟶ G) {T U : Scheme.{0}} (y : T ⟶ S) (i : U ⟶ T)
    (h : (cartesianStableFamilyFunctor (i ≫ y)).map a =
      (cartesianStableFamilyFunctor (i ≫ y)).map b) :
    (cartesianStableFamilyFunctor i).map ((cartesianStableFamilyFunctor y).map a) =
      (cartesianStableFamilyFunctor i).map ((cartesianStableFamilyFunctor y).map b) := by
  let e := cartesianStableFamilyComposition (g := g) (n := n) y i
  apply (cancel_mono (e.hom.app G)).mp
  exact (e.hom.naturality a).trans
    ((congrArg (e.hom.app F ≫ ·) h).trans (e.hom.naturality b).symm)

private abbrev reducedTest (B : Type) [CommRing B] (I : Ideal B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private theorem reductionPower (B : Type) [CommRing B] [IsLocalRing B] (d : ℕ)
    [IsLocalRing (B ⧸ (IsLocalRing.maximalIdeal B ^ (d + 1)))] :
    IsLocalRing.maximalIdeal (B ⧸ (IsLocalRing.maximalIdeal B ^ (d + 1))) ^ (d + 1) = ⊥ := by
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal B ^ (d + 1))
  rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow f, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

variable [IsLocallyNoetherian S]

/-- It suffices to rule out marked automorphisms of the source over Artinian tests
which reduce to the identity modulo a nonzero ideal killed by the maximal ideal. -/
theorem actualStableMarked_eq_of_socleRigidity (a b : F ⟶ G)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b)
    (hr : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (y : Spec (CommRingCat.of B) ⟶ S) (I : Ideal B),
      I ≠ ⊥ → I ≤ IsLocalRing.maximalIdeal B → IsLocalRing.maximalIdeal B * I = ⊥ →
      ∀ u : cartesianStableFamily F y ⟶ cartesianStableFamily F y,
        (cartesianStableFamilyFunctor (reducedTest B I)).map u = 𝟙 _ → u = 𝟙 _) :
    a = b := by
  have all (d : ℕ) : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (y : Spec (CommRingCat.of B) ⟶ S), IsLocalRing.maximalIdeal B ^ (d + 1) = ⊥ →
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b := by
    induction d with
    | zero =>
      intro B _ _ _ y hm
      rw [pow_one] at hm
      let _ : IsDomain B := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hm).isDomain
      apply actualStableMarked_eq_of_geometricFibres
      intro K _ _ u
      exact restrictTwice a b y u (h K (u ≫ y))
    | succ d ih =>
      intro B _ _ _ y hm
      let m := IsLocalRing.maximalIdeal B
      let I := m ^ (d + 1)
      by_cases hI : I = ⊥
      · exact ih B y hI
      have hi : I ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero d)
      have hk : m * I = ⊥ := (pow_succ' m (d + 1)).symm.trans hm
      let _ : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (hi.trans_lt (IsLocalRing.maximalIdeal.isMaximal B).lt_top).ne
      let _ : IsLocalRing (B ⧸ I) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      let i := reducedTest B I
      have he := restrictTwice a b y i (ih (B ⧸ I) (i ≫ y) (reductionPower B d))
      let A := (cartesianStableFamilyFunctor y).map a
      let D := (cartesianStableFamilyFunctor y).map b
      let P := cartesianStableFamilyFunctor (g := g) (n := n) i
      have ht : P.map A = P.map D := he
      have hu : A ≫ inv D = 𝟙 _ := by
        apply hr B y I hI hi hk
        change P.map (A ≫ inv D) = 𝟙 _
        rw [Functor.map_comp, Functor.map_inv, ht, IsIso.hom_inv_id]
      exact (cancel_mono (inv D)).mp (hu.trans (IsIso.hom_inv_id D).symm)
  apply actualStableMarked_eq_of_artinTests
  intro B _ _ _ y
  obtain ⟨d, hd⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance
  apply all d B y
  rw [pow_succ, hd, zero_mul, Ideal.zero_eq_bot]

/-- A pair of distinct marked arrows agreeing geometrically forces a nontrivial
automorphism of a single Artinian pullback, trivial modulo a square-zero socle ideal. -/
theorem actualStableMarked_exists_socleAutomorphism (a b : F ⟶ G)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b)
    (hne : a ≠ b) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B)
      (y : Spec (CommRingCat.of B) ⟶ S) (I : Ideal B),
      I ≠ ⊥ ∧ I ≤ IsLocalRing.maximalIdeal B ∧ IsLocalRing.maximalIdeal B * I = ⊥ ∧
        I ^ 2 = ⊥ ∧ ∃ u : cartesianStableFamily F y ⟶ cartesianStableFamily F y,
          (cartesianStableFamilyFunctor (reducedTest B I)).map u = 𝟙 _ ∧ u ≠ 𝟙 _ := by
  by_contra H
  apply hne
  apply actualStableMarked_eq_of_socleRigidity a b h
  intro B _ _ _ y I hI hi hk u hu
  by_contra hn
  have hsq : I ^ 2 = ⊥ := by
    rw [pow_two]
    exact bot_unique ((Ideal.mul_mono_left hi).trans hk.le)
  exact H ⟨B, inferInstance, inferInstance, inferInstance, y, I, hI, hi, hk, hsq, u, hu, hn⟩

end WP.AlgebraicGeometry.MarkedCurves
