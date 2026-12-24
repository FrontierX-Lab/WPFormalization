import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! Compare the actual section-ring maps of two equal marked paths over one ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    {A B C D : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

set_option maxHeartbeats 900000 in
-- Both composites have the identical fixed family endpoints before specializing the path.
/-- Equal marked paths give the same composite of original graded section-ring maps. -/
theorem forwardPathRingHom (a : A ≅ B) (b : B ≅ D) (c : A ≅ C) (d : C ≅ D)
    (h : a ≪≫ b = c ≪≫ d) :
    (forward b).comp (forward a) = (forward d).comp (forward c) := by
  let readPath (e : A ≅ D) : ringOf A →+* ringOf D := forward e
  have h₁ := forward_comp (F := A) (H := B) (J := D) a b
  have h₂ := forward_comp (F := A) (H := C) (J := D) c d
  have hp := congrArg readPath h
  exact h₁.trans (hp.trans h₂.symm)

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
