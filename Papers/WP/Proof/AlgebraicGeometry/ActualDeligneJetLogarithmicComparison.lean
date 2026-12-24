import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetPowerComparison

/-! The second determinant difference in adapted logarithmic frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace Jets

variable {R : Type} [CommRing R] {g n d : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (a : F ≅ G) (b : H ≅ J) (p q : Rˣ)

variable {x : Triple F} {y : Triple G} {z : Triple H} {v : Triple J}

theorem transition
    (h₂ : Adapted a b p q x.two y.two z.two v.two)
    (h₃ : Adapted a b p q x.three y.three z.three v.three)
    (h₄ : Adapted a b p q x.four y.four z.four v.four) :
    z.transition v b = x.transition y a * (q ^ 2 * p) := by
  rw [Triple.transition, Triple.transition, power a b p q h₂, power a b p q h₃,
    power a b p q h₄, ← second_difference p q, mul_inv_rev, mul_pow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem normalized
    (h₂ : Adapted a b p 1 x.two y.two z.two v.two)
    (h₃ : Adapted a b p 1 x.three y.three z.three v.three)
    (h₄ : Adapted a b p 1 x.four y.four z.four v.four) :
    z.transition v b = x.transition y a * p := by
  rw [transition a b p 1 h₂ h₃ h₄, one_pow, one_mul]

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
