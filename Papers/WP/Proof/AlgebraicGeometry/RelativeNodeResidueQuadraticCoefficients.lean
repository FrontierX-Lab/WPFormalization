import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeResidueQuadraticJetLift
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJetCoefficients

/-! The exact three quadratic coefficients after evaluation in the actual residue field. -/

noncomputable section
set_option autoImplicit false

open Algebra

namespace WP.AlgebraicGeometry

private theorem binaryRelation {K : Type*} [CommRing K] (α β γ : RelativeNodeQuadraticJet K)
    (U : RelativeNodeQuadraticJet K := Ideal.Quotient.mk _ (MvPolynomial.X 0))
    (V : RelativeNodeQuadraticJet K := Ideal.Quotient.mk _ (MvPolynomial.X 1))
    (hU : U = Ideal.Quotient.mk _ (MvPolynomial.X 0) := by rfl)
    (hV : V = Ideal.Quotient.mk _ (MvPolynomial.X 1) := by rfl)
    (h : α * U ^ 2 + β * (U * V) + γ * V ^ 2 = U * V) :
    relativeNodeQuadraticJetEvaluate K α = 0 ∧
      relativeNodeQuadraticJetEvaluate K β = 1 ∧ relativeNodeQuadraticJetEvaluate K γ = 0 := by
  rw [hU, hV] at h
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
  rw [← map_pow, ← map_pow, ← map_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial] at h
  have hCross : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 =
      MvPolynomial.monomial b 1 := by
    change MvPolynomial.monomial (Finsupp.single 0 1) 1 * MvPolynomial.monomial (Finsupp.single 1 1) 1 = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hCross] at h
  exact relativeNodeQuadraticJet_monomialRelation a b c ha hb hc hab hac hbc α β γ h

/-- After a base ideal dies in the original point field, the actual split quadratic jet has exact diagonal coefficients zero and actual mixed coefficient one. -/
theorem relativeNodeResidueSplitJet_coefficients
    {R K A : Type*} [CommRing R] [CommRing K] [CommRing A] [Algebra R K] [Algebra R A]
    (w : Fin 2 → A) (p : A →ₐ[R] K) (hw : ∀ i, p (w i) = 0)
    (m : Ideal R) (hm : m ≤ RingHom.ker (algebraMap R K))
    (α β γ : A)
    (h : α * w 0 ^ 2 + β * (w 0 * w 1) + γ * w 1 ^ 2 - w 0 * w 1 ∈
      m.map (algebraMap R A) ⊔ (RingHom.ker p.toRingHom) ^ 3) :
    letI : Algebra (MvPolynomial (Fin 2) R) A := (MvPolynomial.aeval w).toRingHom.toAlgebra
    FormallySmooth (MvPolynomial (Fin 2) R) A →
      p α = 0 ∧ p β = 1 ∧ p γ = 0 := by
  intro hSmooth
  obtain ⟨f, hf, hfCoord⟩ := relativeNodeResidueQuadraticJet_exists_lift w p hw hSmooth
  let q := relativeNodeQuadraticJetEvaluate K
  let I := RingHom.ker p.toRingHom
  let J := RingHom.ker q.toRingHom
  have hfEval (x : A) : q (f x) = p x := AlgHom.congr_fun hf x
  have hMap : I.map f.toRingHom ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    change q (f z) = 0
    exact (hfEval z).trans (show p z = 0 from hz)
  have hCubic : I ^ 3 ≤ RingHom.ker f.toRingHom := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_pow,
      ← relativeNodeQuadraticJetEvaluate_ker_cube K]
    exact Ideal.pow_right_mono hMap 3
  have hBase : m.map (algebraMap R A) ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change f (algebraMap R A r) = 0
    rw [f.commutes, IsScalarTower.algebraMap_apply R K (RelativeNodeQuadraticJet K),
      show algebraMap R K r = 0 from hm hr, map_zero]
  have hImage := (sup_le hBase hCubic) h
  have hEq : f α * (f (w 0)) ^ 2 + f β * (f (w 0) * f (w 1)) + f γ * (f (w 1)) ^ 2 =
      f (w 0) * f (w 1) := by
    exact sub_eq_zero.mp (by simpa only [map_sub, map_add, map_mul, map_pow] using
      (show f (α * w 0 ^ 2 + β * (w 0 * w 1) + γ * w 1 ^ 2 - w 0 * w 1) = 0 from hImage))
  rw [hfCoord 0, hfCoord 1] at hEq
  obtain ⟨hA, hB, hC⟩ := binaryRelation (f α) (f β) (f γ) (h := hEq)
  exact ⟨(hfEval α).symm.trans hA, (hfEval β).symm.trans hB, (hfEval γ).symm.trans hC⟩

end WP.AlgebraicGeometry
