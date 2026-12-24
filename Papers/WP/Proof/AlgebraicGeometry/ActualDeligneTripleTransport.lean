import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenPowerFrame

/-! Base change and marked isomorphisms of relative determinant frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

def TripleFrame.move (x : TripleFrame F) (a : F ≅ G) : TripleFrame G where
  dim₂ := x.dim₂
  dim₃ := x.dim₃
  dim₄ := x.dim₄
  two := x.two.move a
  three := x.three.move a
  four := x.four.move a

def TripleFrame.baseChange (x : TripleFrame F) (f : W ⟶ S) :
    TripleFrame (cartesianStableFamily F f) where
  dim₂ := x.dim₂
  dim₃ := x.dim₃
  dim₄ := x.dim₄
  two := x.two.baseChange f
  three := x.three.baseChange f
  four := x.four.baseChange f

def TripleFrame.restrict {V : Scheme.{0}} {f : W ⟶ S}
    (x : TripleFrame (cartesianStableFamily F f))
    (v : V ⟶ W) : TripleFrame (cartesianStableFamily F (v ≫ f)) :=
  (x.baseChange v).move ((cartesianStableFamilyComposition f v).app F)

def OpenTriple.frame {U : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {s : R} (x : OpenTriple U s)
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (hp : IsUnit ((Spec.preimage p).hom s)) :
    TripleFrame (cartesianStableFamily U p) where
  dim₂ := x.two.rank
  dim₃ := x.three.rank
  dim₄ := x.four.rank
  two := x.two.test.frameOn p hp
  three := x.three.test.frameOn p hp
  four := x.four.test.frameOn p hp

end WP.AlgebraicGeometry.MarkedCurves.Deligne
