import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Defs

/-! Transport of a finite matrix column through commuting ring maps. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {r s : ℕ}

/-- Transport the coefficients of one matrix column through the actual commuting
ring maps when the final comparison is injective. -/
@[elab_without_expected_type]
theorem actualMatrixScalarSpecialization_of_squares {A B C D E I L M U W : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing E] [CommRing I] [CommRing L] [CommRing M]
    [CommRing U] [CommRing W]
    (a : A →+* B) (b : C →+* D) (c : L →+* M)
    (g : A →+* L) (h : B →+* M) (i : C →+* L) (j : D →+* M)
    (p : E →+* A) (q : E →+* C) (t : I →+* B) (w : I →+* D)
    (hg : g.comp p = i.comp q) (hh : h.comp t = j.comp w)
    (h₁ : h.comp a = c.comp g) (h₂ : j.comp b = c.comp i)
    (hj : ∀ x y, j x = j y → x = y)
    (u : Fin r → E) (v : Fin s → I) (κ : U →+* W)
    (m : U →+* B) (n : W →+* D) (z : W →+* M)
    (hm : ∀ x, h (m x) = z (κ x)) (hn : ∀ y, j (n y) = z y)
    (X : Matrix (Fin s) (Fin r) U) (l : Fin r)
    (hx : a (p (u l)) = ∑ k, m (X k l) * t (v k)) :
    b (q (u l)) = ∑ k, n (κ (X k l)) * w (v k) := by
  have e (x : E) : g (p x) = i (q x) := DFunLike.congr_fun hg x
  have d (x : I) : h (t x) = j (w x) := DFunLike.congr_fun hh x
  apply hj
  calc
    j (b (q (u l))) = c (i (q (u l))) := DFunLike.congr_fun h₂ _
    _ = c (g (p (u l))) := by rw [e]
    _ = h (a (p (u l))) := (DFunLike.congr_fun h₁ _).symm
    _ = _ := by
      rw [hx, map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_mul, hm, hn, d]

end WP.AlgebraicGeometry.MarkedCurves
