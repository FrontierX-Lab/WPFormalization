import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualMixedDegreeOnMovingCuts

import Papers.WP.Proof.AlgebraicGeometry.ActualNefMixedDegreesOnClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualSurfaceMixedDegreeFromRestrictions

/-! Descent from rational ample surface sections on a single proper cover.
All finite cut and Euler calculations occur before taking the real closure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.External

namespace WP.NefFoundations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Only the pure powers along finitely sampled pencils of ample classes need
movable representatives on the base. The surface calculations on the cover
use a common factor for three successive degrees and its integral need not
come with a nef calculus. -/
theorem actualOnePointNefFromMovingSurfaces
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    {P : PsiTheory} (I : IntersectionRealization.{0} P) (g : ℕ)
    {A : Type} [CommRing A] [Algebra ℝ A] (J : A →ₗ[ℝ] ℝ)
    (pull : (I.classes g 1).Carrier →ₐ[ℝ] A)
    (D : V →ₗ[ℝ] (I.classes g 1).Carrier) (S : Set V)
    (hψ : (I.classes g 1).psi 0 ∈ D '' closure S)
    (hκ : (I.classes g 1).kappa₁ ∈ D '' closure S)
    (hRep : ∀ x ∈ S, ∀ y ∈ S,
      ∀ (l : Fin (dimension g 1 + 1)) (W : Y.Opens), genericPoint Y ∈ W →
        ∃ (Z : Scheme.{0}) (i : Z ⟶ Y) (a : ℝ)
          (hc : IsClosedImmersion i) (hf : IsFinite (i ≫ p))
          (hs : IsFinite (pullback.fst f i ≫ f ≫ p)),
          letI : IsClosedImmersion i := hc
          letI : IsFinite (i ≫ p) := hf
          letI : IsFinite (pullback.fst f i ≫ f ≫ p) := hs
          letI : IsClosedImmersion (pullback.fst f i) :=
            MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
          Set.range i ⊆ (W : Set Y) ∧
          (I.classes g 1).integral (((l.val : ℝ) • D x + D y) ^ dimension g 1) =
            a * (actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) : ℝ) ∧
          J (pull (((l.val : ℝ) • D x + D y) ^ dimension g 1)) =
            a * (actualProperCycleDegree (f ≫ p)
              (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) : ℝ))
    (cuts : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℕ, 1 ≤ k → k < dimension g 1 →
      let M := fun j : ℕ => J (pull (D x) ^ (dimension g 1 - j) * pull (D y) ^ j)
      ∃ (s : ℝ) (a b : ℕ) (c u v K : ℝ) (χ : ℕ → ℕ → ℝ),
        0 < s ∧ 0 < a ∧ 0 ≤ K ∧
        (a : ℝ) = s * M (k - 1) ∧ (b : ℝ) = s * M k ∧ c = s * M (k + 1) ∧
        (∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j) ∧
        (∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + c * j) ∧
        ∀ l : ℕ, χ (b * l) (a * l) ≤ K * (l + 1)) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨r, hr, hp⟩ :=
    exists_actualMixedDegreeOnMovingCuts f p h hne (I.classes g 1).integral J pull
  refine ⟨⟨I, ⟨fun z => z ∈ D '' closure S, ?_⟩, hψ, hκ⟩⟩
  rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ k hk hkD
  refine actualNefMixedDegrees_on_closure D (I.classes g 1).integral S
    (dimension g 1) k ?_ hv hw
  intro x hx y hy
  let n := dimension g 1
  let value (j : ℕ) := (I.classes g 1).integral (D x ^ (n - j) * D y ^ j)
  let M (j : ℕ) := J (pull (D x) ^ (n - j) * pull (D y) ^ j)
  have hval (j : ℕ) (hj : j ≤ n) : M j = (r : ℝ) * value j := by
    have t := hp (D x) (D y) n (hRep x hx y hy) (n - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at t
    exact t
  obtain ⟨s, a, b, c, u, v, B, χ, hs, ha, hB, h₁, h₂, h₃, hX, hY, hg⟩ :=
    cuts x hx y hy k hk hkD
  have hd := actualSurfaceMixedDegree_from_restrictions χ u v B a b c ha hB hX hY hg
  have hk' : k < n := hkD
  rw [h₁, h₂, h₃] at hd
  change s * M (k - 1) * (s * M (k + 1)) ≤ (s * M k) ^ 2 at hd
  rw [hval (k - 1) ((Nat.sub_le k 1).trans hk'.le),
    hval (k + 1) hk', hval k hk'.le] at hd
  have rescale (z : ℝ) : s * ((r : ℝ) * z) = (s * r) * z := (mul_assoc _ _ _).symm
  rw [rescale, rescale, rescale, mul_mul_mul_comm, ← sq,
    mul_pow (s * r) (value k) 2] at hd
  exact le_of_mul_le_mul_left hd (pow_pos (mul_pos hs (Nat.cast_pos.mpr hr)) 2)

end WP.NefFoundations
