import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenDeterminantBasis

/-! Principal frames of the determinant difference and their natural transition functions. -/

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

structure OpenTriple (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    (s : A) where
  two : OpenBasis F s 2
  three : OpenBasis F s 3
  four : OpenBasis F s 4

local notation "ground" => Spec (CommRingCat.of ℂ)

/-- Every actual stable marked affine family has a determinant frame near a given complex point. -/
theorem exists_openTriple [Algebra ℂ A] (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)
    (hr : 2 < 2 * g + n) (z : ground ⟶ Spec (CommRingCat.of A)) :
    ∃ (a : A) (s : Localization.Away a)
      (w : ground ⟶ Spec (CommRingCat.of (Localization.Away s))),
      w ≫ Spec.algebraMap (Localization.Away a) (Localization.Away s) ≫
        Spec.algebraMap A (Localization.Away a) = z ∧
      Nonempty (OpenTriple (cartesianStableFamily F
        (Spec.algebraMap A (Localization.Away a))) s) := by
  obtain ⟨a,s,w,hw,h⟩ := stable_triple_near F hr z
  obtain ⟨i,x,hx⟩ := h 2 (by decide) (by decide)
  obtain ⟨j,y,hy⟩ := h 3 (by decide) (by decide)
  obtain ⟨k,z,hz⟩ := h 4 (by decide) (by decide)
  exact ⟨a,s,w,hw,⟨⟨⟨i,x,hx⟩,⟨j,y,hy⟩,⟨k,z,hz⟩⟩⟩⟩

namespace OpenTriple

variable (x : OpenTriple F s) (y : OpenTriple G t)

def read (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (hp : IsUnit ((Spec.preimage p).hom s)) : Triple (cartesianStableFamily F p) :=
  ⟨_,_,_,x.two.basis p hp,x.three.basis p hp,x.four.basis p hp⟩

theorem overlap
    (p : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (q : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of B))
    (hp : IsUnit ((Spec.preimage p).hom s)) (hq : IsUnit ((Spec.preimage q).hom t))
    (a : cartesianStableFamily F p ≅ cartesianStableFamily G q)
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (b : cartesianStableFamily F (u ≫ p) ≅ cartesianStableFamily G (u ≫ q))
    (he : b ≪≫ direct G q u = direct F p u ≪≫ changedIso a u) :
    Units.map (Spec.preimage u).hom.toMonoidHom
      ((x.read p hp).transition (y.read q hq) a) =
        (x.read (u ≫ p) (stays hp u)).transition (y.read (u ≫ q) (stays hq u)) b := by
  simp only [read, Triple.transition, map_mul, map_pow, map_inv]
  rw [OpenBasis.overlap _ _ p q hp hq a u b he,
    OpenBasis.overlap _ _ p q hp hq a u b he,
    OpenBasis.overlap _ _ p q hp hq a u b he]

end OpenTriple

end WP.AlgebraicGeometry.MarkedCurves.Deligne
