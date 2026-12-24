import Papers.WP.Proof.External.IntersectionTheory

/-! Classical one-point nef data for a given intersection pairing. -/

set_option autoImplicit false
noncomputable section
universe u
namespace WP.External

/-- Classical nef mixed-intersection calculus, to be instantiated by projective orbifold classes. -/
structure NefIntersectionCalculus {g n : ℕ} (D : DMClasses.{u} g n) where
  Nef : D.Carrier → Prop
  teissier : ∀ a b : D.Carrier, Nef a → Nef b → ∀ k : ℕ, 1 ≤ k → k < dimension g n →
    D.integral (a^(dimension g n-(k-1))*b^(k-1)) *
      D.integral (a^(dimension g n-(k+1))*b^(k+1)) ≤
        D.integral (a^(dimension g n-k)*b^k)^2

/-- This records the geometric realization and classical nefness.
No numerical inequality is a field. -/
structure OnePointNefRealization (P : PsiTheory) (g : ℕ) where
  realization : IntersectionRealization.{u} P
  calculus : NefIntersectionCalculus (realization.classes g 1)
  psi_nef : calculus.Nef ((realization.classes g 1).psi 0)
  kappa_nef : calculus.Nef ((realization.classes g 1).kappa₁)

end WP.External
