import Papers.WP.Proof.AlgebraicGeometry.ActualMixedDegreeOnMovingCuts
import Papers.WP.Proof.External.Classical.ActualSurfaceIndexFromExactTwists

/-!
# Descent of the three point cuts themselves

A cover may depend on the pencil and on the chosen surface section. The
same generic degree must occur in the three consecutive mixed degrees.
We absorb it into the positive scale while keeping the actual point
schemes and the entire cohomology grid unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K]

/-- Transfer a geometric cut along equality of only the three required
numbers up to a common positive factor. -/
theorem ExactSurfaceCycleCut.descend {M N : ℕ → ℝ} {k : ℕ} (h : ExactSurfaceCycleCut K M k)
    (r : ℝ) (hr : 0 < r)
    (h₁ : M (k - 1) = r * N (k - 1)) (h₂ : M k = r * N k)
    (h₃ : M (k + 1) = r * N (k + 1)) : ExactSurfaceCycleCut K N k := by
  obtain ⟨T, p, hp, X, Y, Z, s, hx, hs, hX, hY, hZ, E⟩ := h
  refine ⟨T, p, hp, X, Y, Z, s * r, hx, mul_pos hs hr, ?_, ?_, ?_, E⟩
  · rw [hX, h₁, mul_assoc]
  · rw [hY, h₂, mul_assoc]
  · rw [hZ, h₃, mul_assoc]

/-- Descent at one pair and one index. Only the powers of the n+1 pencil
members have to be represented over each dense open of the base. -/
theorem exactSurfaceCuts_on_moving_pencil
    {X Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    (I : A →ₗ[ℝ] ℝ) (J : B →ₗ[ℝ] ℝ) (pull : A →ₐ[ℝ] B)
    (x y : A) (n k : ℕ) (hd : k < n)
    (hRep : ∀ (l : Fin (n + 1)) (W : Y.Opens), genericPoint Y ∈ W →
        ∃ (Z : Scheme.{0}) (i : Z ⟶ Y) (a : ℝ)
          (hc : IsClosedImmersion i) (hf : IsFinite (i ≫ p))
          (hs : IsFinite (pullback.fst f i ≫ f ≫ p)),
          letI : IsClosedImmersion i := hc
          letI : IsFinite (i ≫ p) := hf
          letI : IsFinite (pullback.fst f i ≫ f ≫ p) := hs
          letI : IsClosedImmersion (pullback.fst f i) :=
            MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
          Set.range i ⊆ (W : Set Y) ∧
          I (((l.val : ℝ) • x + y) ^ n) =
            a * (actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) : ℝ) ∧
          J (pull (((l.val : ℝ) • x + y) ^ n)) =
            a * (actualProperCycleDegree (f ≫ p)
              (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) : ℝ))
    (cut : ExactSurfaceCycleCut K
      (fun j => J (pull x ^ (n - j) * pull y ^ j)) k) :
    ExactSurfaceCycleCut K (fun j => I (x ^ (n - j) * y ^ j)) k := by
  obtain ⟨r, hr, hp⟩ := exists_actualMixedDegreeOnMovingCuts f p h hne I J pull
  have hval (j : ℕ) (hj : j ≤ n) :
      J (pull x ^ (n - j) * pull y ^ j) = (r : ℝ) * I (x ^ (n - j) * y ^ j) := by
    have ht := hp x y n hRep (n - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at ht
    exact ht
  exact cut.descend r (Nat.cast_pos.mpr hr) (hval (k - 1) ((Nat.sub_le k 1).trans hd.le))
    (hval k hd.le) (hval (k + 1) hd)

end WP.NefFoundations
