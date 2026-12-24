import Papers.WP.Proof.AlgebraicGeometry.ActualMixedTopDegreeFromPowers
import Papers.WP.Proof.AlgebraicGeometry.ActualFaithfulDomainOrbitPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualFreePointMovingCartierFamily

/-! Mixed top-degree transfer on one faithful quotient chart. The bad fibres of
the given proper morphism outside the chart are unrestricted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.NefFoundations

/-- For the chosen pencil, produce the moving cuts and recover the mixed
projection formula from its pure-power cycle representatives. The factors
clearing powers are allowed to depend on the pencil member. -/
theorem exists_actualFaithfulActionMixedDegree
    {K A R B G : Type} [Field K] [Infinite K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    [IrreducibleSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (n : ℕ) (d : Fin (n + 1) → ℕ) (hd : ∀ k, 0 < d k)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBase : ∀ k (x : Proj 𝒜), ∃ a : 𝒜 (d k), x ∈ Proj.basicOpen 𝒜 (a : A))
    (hDim : topologicalKrullDim (Proj 𝒜) = n)
    [CommRing R] [CommRing B] [Group G] [Fintype G] [Algebra K B] [Algebra R B]
    [IsDomain B] [Algebra.FiniteType K B]
    [MulSemiringAction G B] [FaithfulSMul G B] [SMulCommClass G R B] [SMulCommClass G K B]
    [Algebra.IsInvariant R B G]
    {X : Scheme.{0}} (f : X ⟶ Proj 𝒜) [IsProper f]
    (u : Spec (CommRingCat.of B) ⟶ X)
    (v : Spec (CommRingCat.of R) ⟶ Proj 𝒜) [IsOpenImmersion v]
    (sq : IsPullback u (Spec.map (CommRingCat.ofHom (algebraMap R B))) f v)
    (hinj : Function.Injective (algebraMap R B))
    {L D E : Type*} [Field L] [CharZero L] [CommRing D] [CommRing E]
    [Algebra L D] [Algebra L E] (I : D →ₗ[L] L) (J : E →ₗ[L] L)
    (pull : D →ₐ[L] E) (x y : D) :
    ∃ cut : ∀ k, ActualCoveredCartierCut 𝒜 p f n (d k),
      (∀ k, Set.range (cut k).inclusion ⊆ Set.range v ∧
        0 < actualProperCycleDegree p (cut k).targetCycle ∧
        0 < actualProperCycleDegree (f ≫ p) (cut k).sourceCycle) ∧
      ((∀ k : Fin (n + 1), ∃ a : L,
        I (((k.val : L) • x + y) ^ n) =
          a * (actualProperCycleDegree p (cut k).targetCycle : L) ∧
        J (pull (((k.val : L) • x + y) ^ n)) =
          a * (actualProperCycleDegree (f ≫ p) (cut k).sourceCycle : L)) →
      ∀ k, k ≤ n → J (pull x ^ k * pull y ^ (n - k)) =
        (Fintype.card G : L) * I (x ^ k * y ^ (n - k))) := by
  obtain ⟨ev, _, hfree⟩ := exists_actualFaithfulDomainOrbitPoint K G (1 : B) one_ne_zero
  obtain ⟨cut, hc, _⟩ := exists_actualFreePointMovingCartierFamily 𝒜 p d n hd hConst
    hBase hDim f u v sq hinj ev hfree
  refine ⟨cut, fun k => ⟨(hc k).1, (hc k).2.1, (hc k).2.2.1⟩, ?_⟩
  intro hrep
  let t : Fin (n + 1) → L := fun k => (k.val : L)
  have ht : Function.Injective t := fun _ _ he => Fin.ext (Nat.cast_injective (R := L) he)
  refine actualMixedTopDegree_of_pencil I J pull x y n (Fintype.card G : L) t ht (by simp) ?_
  intro k
  obtain ⟨a, hi, hj⟩ := hrep k
  have hdg : actualProperCycleDegree (f ≫ p) (cut k).sourceCycle =
      (Fintype.card G : ℤ) * actualProperCycleDegree p (cut k).targetCycle := by
    rw [← actualProperCycleDegree_pushforward f p, (hc k).2.2.2, map_zsmul, zsmul_eq_mul,
      Int.cast_id]
  dsimp only [t]
  rw [hj, hi, hdg, Int.cast_mul, Int.cast_natCast, mul_left_comm]

end WP.NefFoundations
