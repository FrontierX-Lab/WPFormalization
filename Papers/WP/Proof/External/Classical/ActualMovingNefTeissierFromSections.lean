import Papers.WP.Proof.External.IntersectionTheory
import Papers.WP.Proof.AlgebraicGeometry.ActualMixedDegreeOnMovingCuts
import Papers.WP.Proof.AlgebraicGeometry.ActualNefMixedDegreesOnClosure
import Papers.WP.Proof.External.Classical.ActualSurfaceIndexFromPointCuts

/-! Descent of the section argument from a proper generically finite cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.External

namespace WP.NefFoundations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Sample pure powers on the base, requiring their pulled-back geometric
representatives over arbitrary dense opens. -/
def MovingPowerRepresentatives
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    {g : ℕ} (B : DMClasses.{0} g 1)
    {A : Type} [CommRing A] [Algebra ℝ A] (J : A →ₗ[ℝ] ℝ)
    (pull : B.Carrier →ₐ[ℝ] A) (D : V →ₗ[ℝ] B.Carrier) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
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
          B.integral (((l.val : ℝ) • D x + D y) ^ dimension g 1) =
            a * (actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) : ℝ) ∧
          J (pull (((l.val : ℝ) • D x + D y) ^ dimension g 1)) =
            a * (actualProperCycleDegree (f ≫ p)
              (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) : ℝ)

/-- All pairs of classes on the boundary follow from moving ample
representatives, point cuts and restrictions of sections on the cover. -/
theorem actualMovingTeissierFromSections
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    (g : ℕ) (B : DMClasses.{0} g 1)
    {A : Type} [CommRing A] [Algebra ℝ A] (J : A →ₗ[ℝ] ℝ)
    (pull : B.Carrier →ₐ[ℝ] A)
    (D : V →ₗ[ℝ] B.Carrier) (S : Set V)
    (hRep : MovingPowerRepresentatives f p B J pull D S)
    (cuts : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℕ, 1 ≤ k → k < dimension g 1 →
      SurfaceCycleSectionCut K
        (fun j : ℕ => J (pull (D x) ^ (dimension g 1 - j) * pull (D y) ^ j)) k) :
    ∀ a ∈ D '' closure S, ∀ b ∈ D '' closure S, ∀ k : ℕ, 1 ≤ k → k < dimension g 1 →
      B.integral (a ^ (dimension g 1 - (k - 1)) * b ^ (k - 1)) *
        B.integral (a ^ (dimension g 1 - (k + 1)) * b ^ (k + 1)) ≤
        B.integral (a ^ (dimension g 1 - k) * b ^ k) ^ 2 := by
  obtain ⟨r, hr, hp⟩ :=
    exists_actualMixedDegreeOnMovingCuts f p h hne B.integral J pull
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ k hk hkD
  refine actualNefMixedDegrees_on_closure D B.integral S
    (dimension g 1) k ?_ hv hw
  intro x hx y hy
  let n := dimension g 1
  let value (j : ℕ) := B.integral (D x ^ (n - j) * D y ^ j)
  let M (j : ℕ) := J (pull (D x) ^ (n - j) * pull (D y) ^ j)
  have hval (j : ℕ) (hj : j ≤ n) : M j = (r : ℝ) * value j := by
    have t := hp (D x) (D y) n (hRep x hx y hy) (n - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at t
    exact t
  have hd : M (k - 1) * M (k + 1) ≤ M k ^ 2 := (cuts x hx y hy k hk hkD).teissier
  have hk' : k < n := hkD
  rw [hval (k - 1) ((Nat.sub_le k 1).trans hk'.le),
    hval (k + 1) hk', hval k hk'.le, mul_mul_mul_comm, ← sq,
    mul_pow (r : ℝ) (value k) 2] at hd
  exact le_of_mul_le_mul_left hd (pow_pos (Nat.cast_pos.mpr hr) 2)

end WP.NefFoundations
