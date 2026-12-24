import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchEvaluation

/-! Each power of the actual relative logarithmic line has scalar
coefficients at complex points, transforming by the corresponding power
of the original frame change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G
variable {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {t : Point G.prestable.curve}

def inFrame (G : StableMarkedCurveFamily (pt R) g n) (t : Point G.prestable.curve)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size) : Prop :=
  ⊤ ≤ t ⁻¹ᵁ charts G i

theorem inFrame.exists_at (G : StableMarkedCurveFamily (pt R) g n)
    (t : Point G.prestable.curve) : ∃ i, inFrame G t i := by
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((actualStableLogarithmicFiniteFrames_arbitraryBase G).covers.symm ▸
      TopologicalSpace.Opens.mem_top (t (IsLocalRing.closedPoint ℂ)))
  refine ⟨i,fun z _ => ?_⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
  exact hi

theorem inFrame.inside (hi : inFrame G t i) : ⊤ ≤ t ⁻¹ᵁ W O i :=
  fun _ h => ⟨trivial,hi h⟩

theorem inFrame.both (hi : inFrame G t i) (hj : inFrame G t j) :
    ⊤ ≤ t ⁻¹ᵁ (charts G i ⊓ charts G j) := fun _ h => ⟨hi h,hj h⟩

def reading (G : StableMarkedCurveFamily (pt R) g n) (v : actualStablePowerPiece G d)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size)
    (t : Point G.prestable.curve) :=
  Forget.Fibre.Patch.reading _ ((readSection G v).val i) t

def turn (G : StableMarkedCurveFamily (pt R) g n)
    (i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size)
    (t : Point G.prestable.curve) :=
  Forget.Fibre.Patch.reading _ (coeff G i j) t

theorem turn_ne (hi : inFrame G t i) (hj : inFrame G t j) : turn G i j t ≠ 0 := by
  rw [turn, Forget.Fibre.Patch.reading_eq _ (hi.both hj)]
  exact ((actualOpenFrameTransition (charts G) (A).frame i j).isUnit.map
    (actualMarkedOpenEvaluation t _ (hi.both hj))).ne_zero

theorem reading_change (v : actualStablePowerPiece G d)
    (hi : inFrame G t i) (hj : inFrame G t j) :
    reading G v i t = turn G i j t ^ d * reading G v j t := by
  rw [reading,reading,turn,Forget.Fibre.Patch.reading_eq _ hi.inside,
    Forget.Fibre.Patch.reading_eq _ hj.inside,Forget.Fibre.Patch.reading_eq _ (hi.both hj)]
  exact actualLinePowerRationalFrameEvaluation_transition (charts G) (coeff G) t
    hi.inside hj.inside (hi.both hj) (readSection G v)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
