import Papers.WP.Proof.AlgebraicGeometry.ActualProjPowerChartRing
import Mathlib.Algebra.MvPolynomial.Eval

/-! Common-degree chart ratios continue to generate after replacing a homogeneous denominator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]
  {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s : A} (hs : s ∈ G d)

private abbrev scalars (r : A) : R →+* Away G r :=
  (fromZeroRingHom G _).comp (algebraMap R (G 0))

private abbrev power_mem (k : ℕ) : s ^ (k + 1) ∈ G ((k + 1) • d) :=
  SetLike.pow_mem_graded _ hs

/-- Passing to the actual positive power of a standard denominator preserves
surjectivity of the polynomial coordinate expressions, with the same numerator sections. -/
theorem actualProjPowerChartRatios_surjective (_hd : 0 < d) (k : ℕ)
    (v : ι → G ((k + 1) • d)) :
    letI : Algebra R (Away G s) := (scalars s).toAlgebra
    letI : Algebra R (Away G (s ^ (k + 1))) := (scalars (s ^ (k + 1))).toAlgebra
    Function.Surjective (aeval (R := R) (fun i => Away.mk G hs (k + 1) (v i).val (v i).property)) →
      Function.Surjective (aeval (R := R) (fun i => Away.mk G (power_mem hs k) 1
        (v i).val (by simpa only [one_nsmul] using (v i).property))) := by
  let : Algebra R (Away G s) := (scalars s).toAlgebra
  let : Algebra R (Away G (s ^ (k + 1))) := (scalars (s ^ (k + 1))).toAlgebra
  intro ha
  let a : MvPolynomial ι R →ₐ[R] Away G s :=
    aeval (fun i => Away.mk G hs (k + 1) (v i).val (v i).property)
  let b : MvPolynomial ι R →ₐ[R] Away G (s ^ (k + 1)) :=
    aeval (fun i => Away.mk G (power_mem hs k) 1
      (v i).val (by simpa only [one_nsmul] using (v i).property))
  let f := actualProjPowerChartRingMap hs k
  have h : f.comp a.toRingHom = b.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change f (a (C c)) = b (C c)
      rw [show a (C c) = algebraMap R (Away G s) c from a.commutes c,
        show b (C c) = algebraMap R (Away G (s ^ (k + 1))) c from b.commutes c]
      change f (fromZeroRingHom G _ (algebraMap R (G 0) c)) =
        fromZeroRingHom G _ (algebraMap R (G 0) c)
      exact awayMap_fromZeroRingHom G (SetLike.pow_mem_graded k hs) (pow_succ' s k) _
    · intro i
      change f (a (X i)) = b (X i)
      dsimp only [a, b]
      rw [aeval_X, aeval_X]
      exact actualProjPowerChartRingMap_ratio hs k (v i).val (v i).property
  have hSurj : Function.Surjective (f.comp a.toRingHom) :=
    (actualProjPowerChartRingMap_surjective hs k).comp ha
  rw [h] at hSurj
  exact hSurj

end WP.AlgebraicGeometry.MarkedCurves
