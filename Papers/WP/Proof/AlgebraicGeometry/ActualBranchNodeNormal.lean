import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeDenominators

/-! Normality of xy = d over any integrally closed domain for nonzero d. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open WP.AlgebraicGeometry.UniversalSmoothing.NodeLaurent
open LaurentPolynomial

variable {R : Type} [CommRing R] (d : R)

variable [IsDomain R]

theorem node_domain (hd : d ≠ 0) : IsDomain (NodeRing R d) :=
  Function.Injective.isDomain _ (branch_injective d hd false)

set_option maxHeartbeats 1100000 in
-- Lift integral elements to the two normal Laurent rings and descend the common scalar.
theorem node_normal [IsIntegrallyClosed R] (hd : d ≠ 0) :
    IsIntegrallyClosed (NodeRing R d) := by
  let A := NodeRing R d
  let B := LaurentPolynomial R
  let : IsDomain A := node_domain d hd
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B
    (Submonoid.powers (Polynomial.X : Polynomial R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)
  let α := algebraMap A (FractionRing A)
  let γ := algebraMap B (FractionRing B)
  let c (b) : A →ₐ[R] B := coordinateMap R d b
  let ψ (b) : FractionRing A →+* FractionRing B :=
    IsFractionRing.map (j := (c b).toRingHom) (branch_injective d hd b)
  have he (b : Bool) (z : A) : ψ b (α z) = γ (c b z) :=
    IsLocalization.map_eq _ _
  apply (isIntegrallyClosed_iff (FractionRing A)).mpr
  intro x hx
  have h (b : Bool) : ∃ f : B, γ f = ψ b x := by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    exact _root_.IsIntegral.map_of_comp_eq (c b).toRingHom (ψ b)
      (RingHom.ext fun z => (he b z).symm) hx
  choose f hf using h
  obtain ⟨r, y, hr, hy⟩ := clear_branch d hd (f false)
  let a := algebraMap R A r
  have ha : a ≠ 0 := by
    intro hh
    unfold a at hh
    have hz : r • (1 : B) = 0 := by
      rw [Algebra.smul_def, mul_one, ← (c false).commutes, hh, map_zero]
    exact hr ((smul_eq_zero.mp hz).resolve_right one_ne_zero)
  have hy' : α y = α a * x := by
    apply (ψ false).injective
    rw [map_mul, he, he, ← hf, ← map_mul]
    apply congrArg γ
    rw [(c false).commutes]
    rw [Algebra.smul_def] at hy
    exact hy
  have hc (b) : ∃ g : B, coordinateMap R d b y = r • g := by
    refine ⟨f b, ?_⟩
    apply IsFractionRing.injective B (FractionRing B)
    change γ (c b y) = γ (r • f b)
    rw [← he, hy', map_mul, he, (c b).commutes, ← hf, ← map_mul, Algebra.smul_def]
  obtain ⟨z, hz⟩ := descend_scalar d y r hc
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ (show α a ≠ 0 from fun h₀ =>
    ha (IsFractionRing.injective A (FractionRing A) (h₀.trans (map_zero α).symm)))
  change α a * α z = α a * x
  rw [← hy', hz, Algebra.smul_def, map_mul]


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
