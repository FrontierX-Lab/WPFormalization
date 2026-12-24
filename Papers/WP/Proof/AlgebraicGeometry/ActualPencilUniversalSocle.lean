import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniversalReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilArtinLift

/-! Existence of a lift of any specified cartesian square of the universal
pencil. The parameter and the family map agree on the nose with the input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {m g : ℕ} {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ A]

private theorem zero (j : Primitive m g) (h : weight m g j = 0) : j = none := by
  rcases j with _ | (_ | _) <;> simp [weight] at *

private theorem small (j : Primitive m g) : weight m g j ≤ 2 := by
  rcases j with _ | (_ | _) <;> simp [weight]

theorem lift_universal_socle {e : A} (he : e ≠ 0) (hsq : e * e = 0)
    (hm : ∀ b ∈ IsLocalRing.maximalIdeal A, b * e = 0)
    {X Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (H : IsPullback i r q (cut e))
    {u : Spec (CommRingCat.of (A ⧸ Ideal.span {e})) ⟶ Spec (CommRingCat.of (param m g))}
    (hu : u ≫ Spec.algebraMap ℂ (param m g) = cut e ≫ Spec.algebraMap ℂ A)
    {w : Z ⟶ curve (universalParameter m g)} (hw : IsPullback w r (family m g) u) :
    ∃ (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (param m g)))
      (v : X ⟶ curve (universalParameter m g)),
      t ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ A ∧
      cut e ≫ t = u ∧ i ≫ v = w ∧ IsPullback v q (family m g) t := by
  let S := standardAffineFrame (universalParameter m g)
  let B := S.baseChange hw
  obtain ⟨T, E, hE, _⟩ := lift_step he hsq hm H (d := weight m g) (o := none)
    rfl zero B (B.difference small)
  exact lift_universal_frame (Ideal.Quotient.mkₐ ℂ (Ideal.span {e})) H hu hw
    (S.reduces_baseChange hw) E hE

theorem lift_universal_artin [IsArtinianRing A] {K : Type} [Field K] [Algebra ℂ K]
    (ρ : A →ₐ[ℂ] K) (hρ : Function.Surjective ρ)
    {X Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of K)} (H : IsPullback i r q (specArrow ρ))
    {u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (param m g))}
    (hu : u ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ K)
    {w : Z ⟶ curve (universalParameter m g)} (hw : IsPullback w r (family m g) u) :
    ∃ (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (param m g)))
      (v : X ⟶ curve (universalParameter m g)),
      t ≫ Spec.algebraMap ℂ (param m g) = Spec.algebraMap ℂ A ∧
      specArrow ρ ≫ t = u ∧ i ≫ v = w ∧ IsPullback v q (family m g) t := by
  let S := standardAffineFrame (universalParameter m g)
  let B := S.baseChange hw
  obtain ⟨T, E, hE, _⟩ := lift_artin ρ.toRingHom hρ H (d := weight m g) (o := none)
    rfl zero B (B.difference small)
  exact lift_universal_frame ρ H (hu.trans (specArrow_over ρ).symm) hw
    (S.reduces_baseChange hw) E hE

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
