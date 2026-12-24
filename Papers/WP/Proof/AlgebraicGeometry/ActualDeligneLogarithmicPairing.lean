import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePowerDeterminantPullback

/-! The determinant ratio of degrees two, three and four of the logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {g n d r s t : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

/-- Frames for the three factors in the second determinant difference. -/
structure Triple (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) where
  dim₂ : ℕ
  dim₃ : ℕ
  dim₄ : ℕ
  two : SectionBasis F 2 dim₂
  three : SectionBasis F 3 dim₃
  four : SectionBasis F 4 dim₄

namespace Triple

variable (x : Triple F) (y : Triple G) (z : Triple H)

/-- The transition on det H⁰(L⁴) ⊗ det H⁰(L²) ⊗ det H⁰(L³)⁻². -/
def transition (a : F ≅ G) : Rˣ :=
  x.four.unit y.four a * x.two.unit y.two a * (x.three.unit y.three a)⁻¹ ^ 2

theorem transition_id : x.transition x (Iso.refl F) = 1 := by
  simp [transition, SectionBasis.unit_id]

theorem transition_comp (a : F ≅ G) (b : G ≅ H) :
    x.transition z (a ≪≫ b) = y.transition z b * x.transition y a := by
  rw [transition, transition, transition, SectionBasis.unit_comp _ y.four,
    SectionBasis.unit_comp _ y.two, SectionBasis.unit_comp _ y.three, mul_inv_rev, mul_pow]
  ac_rfl

theorem transition_inv (a : F ≅ G) : y.transition x a.symm = (x.transition y a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transition_comp, Iso.self_symm_id, transition_id]

end Triple

end WP.AlgebraicGeometry.MarkedCurves.Deligne
