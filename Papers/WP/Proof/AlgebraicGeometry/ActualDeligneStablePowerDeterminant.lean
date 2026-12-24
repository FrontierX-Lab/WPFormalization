import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePowerMatrix

/-! The transition unit of each actual determinant of logarithmic sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {g n d r s t : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

namespace SectionBasis

variable (x : SectionBasis F d r) (y : SectionBasis G d s) (z : SectionBasis H d t)

def factor (a : F ≅ G) : R :=
  if h : r = s then (x.matrix (h.symm ▸ y) a).det else 0

theorem factor_same (y : SectionBasis G d r) (a : F ≅ G) :
    x.factor y a = (x.matrix y a).det := by simp [factor]

theorem factor_id : x.factor x (Iso.refl F) = 1 := by
  rw [factor_same, matrix_id, Matrix.det_one]

theorem factor_comp (a : F ≅ G) (b : G ≅ H) :
    x.factor z (a ≪≫ b) = y.factor z b * x.factor y a := by
  nontriviality R
  obtain rfl := x.length_eq y a
  obtain rfl := y.length_eq z b
  rw [factor_same, factor_same, factor_same, matrix_comp _ y, Matrix.det_mul]

def unit (a : F ≅ G) : Rˣ where
  val := x.factor y a
  inv := y.factor x a.symm
  val_inv := by rw [← factor_comp, Iso.symm_self_id, factor_id]
  inv_val := by rw [← factor_comp, Iso.self_symm_id, factor_id]

theorem unit_comp (a : F ≅ G) (b : G ≅ H) :
    x.unit z (a ≪≫ b) = y.unit z b * x.unit y a :=
  Units.ext (x.factor_comp y z a b)

theorem unit_id : x.unit x (Iso.refl F) = 1 :=
  Units.ext x.factor_id

end SectionBasis

end WP.AlgebraicGeometry.MarkedCurves.Deligne
