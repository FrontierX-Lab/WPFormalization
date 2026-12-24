import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicPairing

/-! Pullback of determinant factors across marked Cartesian comparison squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {g n d r s t : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

private theorem linear_record {A B : Type} [CommRing A] [CommRing B] [Algebra R B]
    {M : Matrix (Fin r) (Fin r) R} {x : Fin r → A} {y : Fin r → B}
    {e : A →+* B} (h : Records x y e M) (hy : LinearIndependent R y)
    (ha : ∀ i, y i = e (x i)) : M = 1 := by
  refine h.unique ?_ hy
  intro j
  simp [Matrix.one_apply, ite_smul, ha]

namespace SectionBasis

theorem unit_move (x : SectionBasis F d r) (a : F ≅ G) :
    x.unit (x.move a) a = 1 := by
  have h := linear_record (x.records (x.move a) a) (x.move a).independent (x.move_val a)
  apply Units.ext
  change x.factor (x.move a) a = 1
  rw [factor_same, h, Matrix.det_one]

variable {F' G' : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}

theorem unit_square (x : SectionBasis F d r) (y : SectionBasis G d s)
    (a : F ≅ G) (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (x' : SectionBasis F' d r) (y' : SectionBasis G' d s) (b : F' ≅ G')
    (f : F' ≅ cartesianStableFamily F p) (k : G' ≅ cartesianStableFamily G p)
    (hx : ∀ i, forward f (x'.val i) = pull F p (x.val i))
    (hy : ∀ i, forward k (y'.val i) = pull G p (y.val i))
    (he : b ≪≫ k = f ≪≫ changedIso a p) :
    Units.map (Spec.preimage p).hom.toMonoidHom (x.unit y a) = x'.unit y' b := by
  rw [x.unit_pull y a p (x'.move f) (y'.move k)
    (fun i => (x'.move_val f i).trans (hx i))
    (fun i => (y'.move_val k i).trans (hy i))]
  have h := congrArg (x'.unit (y'.move k)) he
  rw [unit_comp _ y', unit_comp _ (x'.move f), unit_move, unit_move, one_mul, mul_one] at h
  exact h.symm

end SectionBasis

end WP.AlgebraicGeometry.MarkedCurves.Deligne
