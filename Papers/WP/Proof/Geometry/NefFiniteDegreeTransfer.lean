import Papers.WP.Proof.External.NefIntersection

/-! The common positive degree in actual intersection pullback cancels
from the Khovanskii–Teissier inequality on the original classes. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.NefIntersectionCalculus

/-- Pulling back to a model with a nef calculus transfers its inequality
through the same positive degree on all top intersections. -/
def ofFiniteDegreePullback {g n : ℕ} {D E : DMClasses g n}
    (C : NefIntersectionCalculus E) (pull : D.Carrier →ₐ[ℝ] E.Carrier) (degree : ℝ)
    (hDegree : 0 < degree)
    (hIntegral : ∀ a, E.integral (pull a) = degree * D.integral a) :
    NefIntersectionCalculus D where
  Nef a := C.Nef (pull a)
  teissier a b ha hb k hk hkD := by
    let value (p q : ℕ) := D.integral (a ^ p * b ^ q)
    have pullValue (p q : ℕ) :
        E.integral ((pull a) ^ p * (pull b) ^ q) = degree * value p q := by
      rw [← map_pow, ← map_pow, ← map_mul]
      exact hIntegral _
    have h := C.teissier (pull a) (pull b) ha hb k hk hkD
    simp only [pullValue] at h
    have hProd (x y : ℝ) : degree * x * (degree * y) = degree ^ 2 * (x * y) := by ring
    have hSquare (x : ℝ) : (degree * x) ^ 2 = degree ^ 2 * x ^ 2 := mul_pow _ _ _
    rw [hProd, hSquare] at h
    exact le_of_not_gt fun h' => (not_lt_of_ge h)
      (mul_lt_mul_of_pos_left h' (pow_pos hDegree 2))

end WP.External.NefIntersectionCalculus

namespace WP.External

/-- A finite-degree comparison with a projective nef calculus supplies the
original one-point calculus as soon as the same two pulled classes are nef. -/
def onePointNefRealizationOfFiniteDegreePullback {P : PsiTheory} (I : IntersectionRealization P)
    (g : ℕ) {E : DMClasses g 1} (C : NefIntersectionCalculus E)
    (pull : (I.classes g 1).Carrier →ₐ[ℝ] E.Carrier) (degree : ℝ) (hDegree : 0 < degree)
    (hIntegral : ∀ a, E.integral (pull a) = degree * (I.classes g 1).integral a)
    (hPsi : C.Nef (pull ((I.classes g 1).psi 0)))
    (hKappa : C.Nef (pull (I.classes g 1).kappa₁)) :
    OnePointNefRealization P g where
  realization := I
  calculus := C.ofFiniteDegreePullback pull degree hDegree hIntegral
  psi_nef := hPsi
  kappa_nef := hKappa

end WP.External
