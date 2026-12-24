import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneEquationCentre

/-! Actual affine families have regular numerators and denominators for the
product of the incoming evaluation with the determinant correction. The lifts
agree at the specified point; their equations determine the product on every
fibre admitting the stated cuts, regardless of their labellings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {S : Scheme.{0}} {G : StableMarkedCurveFamily S g n}
    (p : pt R ⟶ S) (X : TripleFrame G) (B : High (cartesianStableFamily G p))

def Terms.num (L : Terms (cartesianStableFamily G p) k m) : R :=
  above (globalBasis B.five) (globalBasis B.six) (globalBasis B.eight)
    L.v L.v' L.w L.w' (X.read p) L.c L.q L.h L.i

def Terms.den (L : Terms (cartesianStableFamily G p) k m) : R :=
  below (globalBasis B.five) (globalBasis B.six) (globalBasis B.eight)
    L.v L.v' L.w L.w' (X.read p) L.c L.q L.h L.i

variable (z : pt ℂ ⟶ pt R) {q : Data (X.read (z ≫ p)) k m}
    {H : Cut (cartesianStableFamily G (z ≫ p)) 3 l}
    {I : Cut (cartesianStableFamily G (z ≫ p)) 2 b}

theorem affine_centre (hz : Function.Surjective (Spec.preimage z).hom) (h : q.Allowed H I) :
    ∃ L : Terms (cartesianStableFamily G p) k m, L.reads (specialize G p z) q H I ∧
      (Spec.preimage z).hom (L.den p X B) ≠ 0 := by
  have ht := at_centre (F := cartesianStableFamily G p)
    (G := cartesianStableFamily G (z ≫ p)) (f := globalBasis B.five)
    (j := globalBasis B.six) (a₈ := globalBasis B.eight)
    (f' := fibreBasis G p z B.five) (j' := fibreBasis G p z B.six)
    (b₈ := fibreBasis G p z B.eight)
    (x₂ := X.two.basis p) (x₃ := X.three.basis p) (x₄ := X.four.basis p)
    (y₂ := X.two.basis (z ≫ p)) (y₃ := X.three.basis (z ≫ p))
    (y₄ := X.four.basis (z ≫ p)) (p := q) (H := H) (I := I)
    (Spec.preimage z).hom (specialize G p z) (specialize_scalar G p z)
    (specialize_high G p z B.five) (specialize_high G p z B.six)
    (specialize_high G p z B.eight) (specialize_low G p z X.two)
    (specialize_low G p z X.three) (specialize_low G p z X.four) hz h
  exact ht

theorem affine_fibre (L : Terms (cartesianStableFamily G p) k m) (h : q.Allowed H I)
    (hr : L.reads (specialize G p z) q H I) :
    ((q.adjust * incoming h : ℂˣ) : ℂ) * (Spec.preimage z).hom (L.den p X B) =
      (Spec.preimage z).hom (L.num p X B) := by
  have ht := at_fibre (F := cartesianStableFamily G p)
    (G := cartesianStableFamily G (z ≫ p)) (f := globalBasis B.five)
    (j := globalBasis B.six) (a₈ := globalBasis B.eight)
    (f' := fibreBasis G p z B.five) (j' := fibreBasis G p z B.six)
    (b₈ := fibreBasis G p z B.eight)
    (x₂ := X.two.basis p) (x₃ := X.three.basis p) (x₄ := X.four.basis p)
    (y₂ := X.two.basis (z ≫ p)) (y₃ := X.three.basis (z ≫ p))
    (y₄ := X.four.basis (z ≫ p)) (p := q) (H := H) (I := I)
    (Spec.preimage z).hom (specialize G p z) (specialize_scalar G p z)
    (specialize_high G p z B.five) (specialize_high G p z B.six)
    (specialize_high G p z B.eight) (specialize_low G p z X.two)
    (specialize_low G p z X.three) (specialize_low G p z X.four) L h hr
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
