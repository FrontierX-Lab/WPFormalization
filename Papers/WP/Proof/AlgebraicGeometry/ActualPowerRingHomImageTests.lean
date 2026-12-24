import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.BigOperators

/-! Ring-homomorphism inputs for the projective column and relation tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Compare a linear combination on two literal ring homomorphisms over
the same scalar readout. -/
theorem actualPowerTransport_sum {D T A B L : Type} [CommRing D] [CommRing T] [CommRing A]
    [CommRing B] [CommRing L] [Algebra D A] [Algebra T B] [Algebra T L]
    {s : ℕ} (ρ : D →+* T) (f : A →+* L) (g : B →+* L)
    (hf : ∀ d, f (algebraMap D A d) = algebraMap T L (ρ d))
    (hg : ∀ t, g (algebraMap T B t) = algebraMap T L t)
    (v : Fin s → A) (z : Fin s → B) (h : ∀ j, f (v j) = g (z j)) (c : Fin s → D) :
    f (∑ j, c j • v j) = g (∑ j, algebraMap T B (ρ (c j)) * z j) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, map_mul, map_mul, hf, hg, h]

variable {R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
    [Algebra R A] [Algebra R B]

/-- A generating-column test can be evaluated on the literal ring homomorphisms.
The target algebra is supplied by their common scalar homomorphism. -/
theorem actualPowerImageTest_of_ringHom {r : ℕ} {P : Set A} {Q : Set B}
    (u : Fin r → A) (w : Fin r → B) (v : P → Q)
    (test : ∀ (S : Type) [CommRing S] [Algebra R S] (f : A →ₐ[R] S) (g : B →ₐ[R] S),
      (∀ i, g (w i) = f (u i)) → ∀ x, g (v x).val = f x.val)
    (σ : R →+* L) (f : A →+* L) (g : B →+* L)
    (hf : ∀ r, f (algebraMap R A r) = σ r) (hg : ∀ r, g (algebraMap R B r) = σ r)
    (h : ∀ i, g (w i) = f (u i)) (x : P) : g (v x).val = f x.val := by
  let : Algebra R L := σ.toAlgebra
  let f' : A →ₐ[R] L := { __ := f, commutes' := hf }
  let g' : B →ₐ[R] L := { __ := g, commutes' := hg }
  exact test L f' g' h x

/-- Evaluate the two homogeneous-degree tests at a pair of literal ring
homomorphisms with the same scalar readout. -/
theorem actualPowerIdentityTest_of_ringHom {P P' : Set A} {Q Q' : Set B}
    (v : P → Q) (w : P' → Q') (z : B)
    (test : ∀ (S : Type) [CommRing S] [Algebra R S] (f : A →ₐ[R] S) (g : B →ₐ[R] S),
      (∀ x, g (v x).val = f x.val) → (∀ x, g (w x).val = f x.val) → g z = 0)
    (σ : R →+* L) (f : A →+* L) (g : B →+* L)
    (hf : ∀ r, f (algebraMap R A r) = σ r) (hg : ∀ r, g (algebraMap R B r) = σ r)
    (hv : ∀ x, g (v x).val = f x.val) (hw : ∀ x, g (w x).val = f x.val) : g z = 0 := by
  let : Algebra R L := σ.toAlgebra
  let f' : A →ₐ[R] L := { __ := f, commutes' := hf }
  let g' : B →ₐ[R] L := { __ := g, commutes' := hg }
  exact test L f' g' hv hw

end WP.AlgebraicGeometry.MarkedCurves
