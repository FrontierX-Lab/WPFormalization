import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNaturalFrames

/-! Trivializing a logarithmic power on the original principal affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
variable {s : R} {u : Fin r → ringOf F}

theorem SectionBasis.column_basis {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (b : SectionBasis G d r) :
    GivesBasis G d b.val := ⟨b.independent,b.span⟩

theorem SectionBasis.move_val {G H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (b : SectionBasis G d r) (a : G ≅ H) (i : Fin r) :
    (b.move a).val i = forward a (b.val i) := rfl

theorem LocalBasis.specialize_val (h : LocalBasis F d s u)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : IsUnit ((Spec.preimage p).hom s)) (i : Fin r) :
    (h.specialize p hp).val i = pull F p (u i) := rfl

theorem LocalBasis.frame (h : LocalBasis F d s u)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : IsUnit ((Spec.preimage p).hom s)) :
    ∀ (q : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)),
      GivesBasis (cartesianStableFamily (cartesianStableFamily F p) q) d
        (fun i => pull (cartesianStableFamily F p) q (pull F p (u i))) := by
  intro q
  have he : IsUnit ((Spec.preimage (q ≫ p)).hom s) := by
    rw [Spec.preimage_comp]
    exact hp.map (Spec.preimage q).hom
  have h' : (fun i => pull (cartesianStableFamily F p) q (pull F p (u i))) =
      ((h.specialize _ he).move (direct F p q)).val := by
    funext i
    rw [SectionBasis.move_val, LocalBasis.specialize_val]
    exact pull_twice F p q (u i)
  rw [h']
  exact SectionBasis.column_basis _

end WP.AlgebraicGeometry.MarkedCurves.Deligne
