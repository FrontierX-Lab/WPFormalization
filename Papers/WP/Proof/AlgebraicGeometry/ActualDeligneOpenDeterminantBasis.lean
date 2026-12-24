import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneDeterminantSquare

/-! A determinant frame on a principal chart, with scalar transport on overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T A B : Type} [CommRing R] [CommRing T] [CommRing A] [CommRing B]
    {g n d : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n}
    {s : A} {t : B}

structure OpenBasis (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    (s : A) (d : ℕ) where
  rank : ℕ
  val : Fin rank → ringOf F
  test : LocalBasis F d s val

theorem stays
    {p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A)}
    (hp : IsUnit ((Spec.preimage p).hom s))
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) :
    IsUnit ((Spec.preimage (u ≫ p)).hom s) := by
  rw [Spec.preimage_comp]
  exact hp.map (Spec.preimage u).hom

namespace OpenBasis

variable (x : OpenBasis F s d) (y : OpenBasis G t d)

def basis (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (hp : IsUnit ((Spec.preimage p).hom s)) :
    SectionBasis (cartesianStableFamily F p) d x.rank :=
  x.test.specialize p hp

theorem basis_val (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (hp : IsUnit ((Spec.preimage p).hom s)) (i : Fin x.rank) :
    (x.basis p hp).val i = pull F p (x.val i) := rfl

theorem basis_transport (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (hp : IsUnit ((Spec.preimage p).hom s))
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (i : Fin x.rank) :
    forward (direct F p u) ((x.basis (u ≫ p) (stays hp u)).val i) =
      pull (cartesianStableFamily F p) u ((x.basis p hp).val i) := by
  rw [basis_val, basis_val, pull_twice]

theorem overlap
    (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (q : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B))
    (hp : IsUnit ((Spec.preimage p).hom s)) (hq : IsUnit ((Spec.preimage q).hom t))
    (a : cartesianStableFamily F p ≅ cartesianStableFamily G q)
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (b : cartesianStableFamily F (u ≫ p) ≅ cartesianStableFamily G (u ≫ q))
    (he : b ≪≫ direct G q u = direct F p u ≪≫ changedIso a u) :
    Units.map (Spec.preimage u).hom.toMonoidHom ((x.basis p hp).unit (y.basis q hq) a) =
      (x.basis (u ≫ p) (stays hp u)).unit (y.basis (u ≫ q) (stays hq u)) b :=
  SectionBasis.unit_square _ _ a u _ _ b (direct F p u) (direct G q u)
    (x.basis_transport p hp u) (y.basis_transport q hq u) he

end OpenBasis

end WP.AlgebraicGeometry.MarkedCurves.Deligne
