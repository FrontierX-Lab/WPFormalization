import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalMarkedSpan

/-! The comparison unit in arbitrary determinant and cotangent frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F)}
    (z : Frame F h) (x : Triple F) (y : Triple (old F h))
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))

def Frame.gauge : Rˣ :=
  (x.transition z.current (Iso.refl _))⁻¹ * y.transition z.previous (Iso.refl _) *
    z.normalizer r

theorem Frame.gauge_spec :
    x.transition z.current (Iso.refl _) * z.gauge x y r * (z.normalizer r)⁻¹ =
      y.transition z.previous (Iso.refl _) * 1 := by
  rw [gauge, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel]

theorem gauge_unique (a b c d : Rˣ) (he : a * d * b⁻¹ = c * (1 * 1 * 1⁻¹)) :
    a⁻¹ * c * b = d := by
  rw [one_mul, inv_one, mul_one, mul_one, mul_inv_eq_iff_eq_mul] at he
  rw [mul_assoc, ← he, inv_mul_cancel_left]

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
