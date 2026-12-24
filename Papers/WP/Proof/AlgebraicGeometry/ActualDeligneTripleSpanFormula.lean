import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicPairing

/-! Compose the two frame restrictions and the middle isomorphism on a span. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R : Type} [CommRing R] {g n : ℕ}

private theorem through {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (x u : Triple F) (y v : Triple G) (e : F ≅ G) :
    x.transition y e = (y.transition v (Iso.refl _))⁻¹ *
      (u.transition v e * x.transition u (Iso.refl _)) := by
  rw [← Triple.transition_inv, ← Triple.transition_comp, ← Triple.transition_comp]
  simp

theorem Triple.span_formula
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (x u : Triple H) (y v : Triple J) (e : H ≅ J)
    (x' u' : Triple F) (y' v' : Triple G) (e' : F ≅ G)
    (α β μ ν a b c : Rˣ)
    (hx : x.transition u (Iso.refl _) * α * μ⁻¹ = x'.transition u' (Iso.refl _) * a)
    (hy : y.transition v (Iso.refl _) * β * ν⁻¹ = y'.transition v' (Iso.refl _) * b)
    (h : u.transition v e * μ * ν⁻¹ = u'.transition v' e' * c) :
    x.transition y e * α * β⁻¹ = x'.transition y' e' * (a * c * b⁻¹) := by
  have hx' := mul_inv_eq_iff_eq_mul.mp hx
  have hy' := mul_inv_eq_iff_eq_mul.mp hy
  have h' := mul_inv_eq_iff_eq_mul.mp h
  rw [through x u y v, through x' u' y' v', eq_mul_inv_iff_mul_eq.mpr hx',
      eq_mul_inv_iff_mul_eq.mpr hy', eq_mul_inv_iff_mul_eq.mpr h']
  simp only [mul_inv_rev, inv_inv]
  have hu : α * α⁻¹ * (β * β⁻¹) * (μ * μ⁻¹) * (ν * ν⁻¹) = 1 := by simp
  have hv (d : Rˣ) : d * (α * α⁻¹ * (β * β⁻¹) * (μ * μ⁻¹) * (ν * ν⁻¹)) = d := by
    rw [hu, mul_one]
  refine Eq.trans ?_ (hv _)
  simp only [mul_assoc, mul_comm, mul_left_comm]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
