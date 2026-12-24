import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalPowerTriple

/-! Every affine test of a determinant open reads the same chosen columns. -/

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

theorem LocalBasis.test (h : LocalBasis F d s u)
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hq : IsUnit ((Spec.preimage q).hom s)) :
    GivesBasis (cartesianStableFamily F q) d (fun i => pull F q (u i)) := by
  let _ : Algebra R T := (Spec.preimage q).hom.toAlgebra
  have e : Spec.algebraMap R T = q := Spec.map_preimage q
  rw [← e]
  exact h T hq

def LocalBasis.specialize (h : LocalBasis F d s u)
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hq : IsUnit ((Spec.preimage q).hom s)) : SectionBasis (cartesianStableFamily F q) d r :=
  ⟨fun i => pull F q (u i),(h.test q hq).1,(h.test q hq).2⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
