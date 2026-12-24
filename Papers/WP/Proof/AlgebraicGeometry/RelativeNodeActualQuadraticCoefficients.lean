import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJetLift
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJetCoefficients

/-! The quadratic coefficient test on the original ambient functions at the split nodal point. -/

noncomputable section
set_option autoImplicit false

open Algebra

namespace WP.AlgebraicGeometry

/-- A genuine split quadratic jet fixes the two diagonal coefficients and the mixed coefficient of any expansion in actual ambient coordinates. -/
theorem relativeNodeSplitJet_coefficients
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (w : Fin 2 → A) (p : A →ₐ[K] K) (hw : ∀ i, p (w i) = 0)
    (α β γ : A)
    (h : α * w 0 ^ 2 + β * (w 0 * w 1) + γ * w 1 ^ 2 - w 0 * w 1 ∈
      (RingHom.ker p.toRingHom) ^ 3) :
    letI : Algebra (MvPolynomial (Fin 2) K) A := (MvPolynomial.aeval w).toRingHom.toAlgebra
    FormallySmooth (MvPolynomial (Fin 2) K) A →
      p α = 0 ∧ p β = 1 ∧ p γ = 0 := by
  intro hSmooth
  obtain ⟨f, hf, hfCoord⟩ := relativeNodeQuadraticJet_exists_lift w p hw hSmooth
  let q := relativeNodeQuadraticJetEvaluate K
  let I := RingHom.ker p.toRingHom
  let J := RingHom.ker q.toRingHom
  have hfEval (x : A) : q (f x) = p x := AlgHom.congr_fun hf x
  have hMap : I.map f.toRingHom ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change q (f z) = 0
    exact (hfEval z).trans (show p z = 0 from hz)
  have hCubic : (I ^ 3).map f.toRingHom ≤ ⊥ := by
    rw [Ideal.map_pow, ← relativeNodeQuadraticJetEvaluate_ker_cube K]
    exact Ideal.pow_right_mono hMap 3
  have hImage := hCubic (Ideal.mem_map_of_mem f.toRingHom h)
  have hEq : f α * (f (w 0)) ^ 2 + f β * (f (w 0) * f (w 1)) + f γ * (f (w 1)) ^ 2 =
      f (w 0) * f (w 1) := by
    exact sub_eq_zero.mp (by simpa only [map_sub, map_add, map_mul, map_pow] using
      (show f (α * w 0 ^ 2 + β * (w 0 * w 1) + γ * w 1 ^ 2 - w 0 * w 1) = 0 from hImage))
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let b : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let c : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have ha : a.degree = 2 := Finsupp.degree_single _ _
  have hb : b.degree = 2 := by simp [b]
  have hc : c.degree = 2 := Finsupp.degree_single _ _
  have hab : a ≠ b := by
    intro e
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
    simp [a, b] at h0
  have hac : a ≠ c := by
    intro e
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
    simp [a, c] at h0
  have hbc : b ≠ c := by
    intro e
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
    simp [b, c] at h0
  rw [hfCoord 0, hfCoord 1, ← map_pow, ← map_pow, ← map_mul,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial] at hEq
  have hCross : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 =
      MvPolynomial.monomial b 1 := by
    change MvPolynomial.monomial (Finsupp.single 0 1) 1 * MvPolynomial.monomial (Finsupp.single 1 1) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hCross] at hEq
  obtain ⟨hA, hB, hC⟩ := relativeNodeQuadraticJet_monomialRelation a b c ha hb hc
    hab hac hbc (f α) (f β) (f γ) hEq
  exact ⟨(hfEval α).symm.trans hA, (hfEval β).symm.trans hB, (hfEval γ).symm.trans hC⟩

end WP.AlgebraicGeometry
