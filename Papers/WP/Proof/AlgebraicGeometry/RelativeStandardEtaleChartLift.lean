import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Etale.StandardEtale

/-! Lifting an actual standard étale affine chart across a surjective map of coefficient rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S]

private def derivativeOpenPair (F : R[X]) (hF : F.Monic) (G : R[X]) : StandardEtalePair R where
  f := F
  monic_f := hF
  g := G * derivative F
  cond := ⟨G, 0, 1, by rw [mul_zero, add_zero, pow_one, mul_comm]⟩

private theorem pair_ext {P Q : StandardEtalePair R} (hf : P.f = Q.f) (hg : P.g = Q.g) : P = Q := by
  cases P
  cases Q
  cases hf
  cases hg
  rfl

private def derivativeOpenEquiv (P : StandardEtalePair R) : (derivativeOpenPair P.f P.monic_f P.g).Ring ≃ₐ[R] P.Ring := by
  let Q := derivativeOpenPair P.f P.monic_f P.g
  have hP : Q.HasMap P.X := by
    refine ⟨P.hasMap_X.1, ?_⟩
    change IsUnit (aeval P.X (P.g * derivative P.f))
    rw [map_mul]
    exact P.hasMap_X.2.mul P.hasMap_X.isUnit_derivative_f
  have hQ : P.HasMap Q.X := by
    refine ⟨Q.hasMap_X.1, ?_⟩
    apply isUnit_of_dvd_unit _ Q.hasMap_X.2
    refine ⟨aeval Q.X (derivative P.f), ?_⟩
    change aeval Q.X (P.g * derivative P.f) = aeval Q.X P.g * aeval Q.X (derivative P.f)
    exact map_mul _ _ _
  refine AlgEquiv.ofAlgHom (Q.lift P.X hP) (P.lift Q.X hQ) (P.hom_ext ?_) (Q.hom_ext ?_)
  · change Q.lift P.X hP (P.lift Q.X hQ P.X) = P.X
    rw [P.lift_X, Q.lift_X]
  · change P.lift Q.X hQ (Q.lift P.X hP Q.X) = Q.X
    rw [Q.lift_X, P.lift_X]

/-- A standard étale affine chart over a quotient has an actual standard étale lift. -/
theorem standardEtalePair_lift (f : R →+* S) (hf : Function.Surjective f) (P : StandardEtalePair S) :
    ∃ Q : StandardEtalePair R, Nonempty ((Q.map f).Ring ≃ₐ[S] P.Ring) := by
  have hF : P.f ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_set_range (f := f) P.f).mpr (Polynomial.map_surjective (f := f) hf P.f)
  obtain ⟨F, hFMap, _, hFMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hF P.monic_f
  obtain ⟨G, hGMap⟩ := Polynomial.map_surjective (f := f) hf P.g
  let Q := derivativeOpenPair F hFMonic G
  have h : Q.map f = derivativeOpenPair P.f P.monic_f P.g := by
    apply pair_ext
    · exact hFMap
    · change Polynomial.map f (G * derivative F) = P.g * derivative P.f
      rw [Polynomial.map_mul, hGMap, ← Polynomial.derivative_map, hFMap]
  exact ⟨Q, ⟨h.symm ▸ derivativeOpenEquiv P⟩⟩

private def standardPairPresentation (Q : StandardEtalePair R) : StandardEtalePresentation R Q.Ring :=
  ⟨Q, Q.X, Q.hasMap_X, by simpa only [Q.lift_X_left, AlgHom.coe_id] using Function.bijective_id⟩

/-- Pulling back the lifted affine chart along the original surjection gives the actual chart. -/
theorem standardEtalePresentation_lift [Algebra R S] (h : Function.Surjective (algebraMap R S))
    {T : Type*} [CommRing T] [Algebra S T] (P : StandardEtalePresentation S T) :
    ∃ Q : StandardEtalePair R, Nonempty (S ⊗[R] Q.Ring ≃ₐ[S] T) := by
  obtain ⟨Q, ⟨e⟩⟩ := standardEtalePair_lift (algebraMap R S) h P.P
  let e₀ : S ⊗[R] Q.Ring ≃ₐ[S] (Q.map (algebraMap R S)).Ring :=
    (standardPairPresentation Q).baseChange.equivRing
  exact ⟨Q, ⟨e₀.trans (e.trans P.equivRing.symm)⟩⟩

end WP.AlgebraicGeometry
