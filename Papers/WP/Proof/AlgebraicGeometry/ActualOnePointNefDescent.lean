import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualMixedDegreeOnMovingCuts

/-! Obtain the original one-point nef realization from a projective model.
Only powers of finitely many nef combinations need cycle representatives,
with no comparison law on all of the cohomology algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.External

namespace WP.NefFoundations

/-- A proper generically finite cover and actual representatives of the
unmixed powers suffice to transport the two specified nef classes. -/
theorem actualOnePointNefDescent
    {K : Type} [Field K] {X Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hne : (f ⁻¹' {genericPoint Y}).Nonempty)
    {P : PsiTheory} (I : IntersectionRealization.{0} P) (g : ℕ)
    {E : DMClasses.{0} g 1} (C : NefIntersectionCalculus E)
    (pull : (I.classes g 1).Carrier →ₐ[ℝ] E.Carrier)
    (hPsi : C.Nef (pull ((I.classes g 1).psi 0)))
    (hKappa : C.Nef (pull (I.classes g 1).kappa₁))
    (hRep : ∀ x y, C.Nef (pull x) → C.Nef (pull y) →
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
          (I.classes g 1).integral (((l.val : ℝ) • x + y) ^ dimension g 1) =
            a * (actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) : ℝ) ∧
          E.integral (pull (((l.val : ℝ) • x + y) ^ dimension g 1)) =
            a * (actualProperCycleDegree (f ≫ p)
              (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) : ℝ)) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨r, hr, hp⟩ :=
    exists_actualMixedDegreeOnMovingCuts f p h hne (I.classes g 1).integral E.integral pull
  refine ⟨⟨I, ⟨fun a => C.Nef (pull a), ?_⟩, hPsi, hKappa⟩⟩
  intro a b ha hb k hk hkD
  let n := dimension g 1
  let value (j : ℕ) := (I.classes g 1).integral (a ^ (n - j) * b ^ j)
  have hval (j : ℕ) (hj : j ≤ n) :
      E.integral (pull a ^ (n - j) * pull b ^ j) = (r : ℝ) * value j := by
    have t := hp a b n (hRep a b ha hb) (n - j) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hj] at t
    exact t
  have H := C.teissier (pull a) (pull b) ha hb k hk hkD
  have hk' : k < n := hkD
  rw [hval (k - 1) ((Nat.sub_le k 1).trans hk'.le), hval (k + 1) hk', hval k hk'.le] at H
  have mulPair (x y : ℝ) : (r : ℝ) * x * ((r : ℝ) * y) = (r : ℝ) ^ 2 * (x * y) := by ring
  rw [mulPair, mul_pow] at H
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  exact le_of_mul_le_mul_left H (pow_pos hr' 2)

end WP.NefFoundations
