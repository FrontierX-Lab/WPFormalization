import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameApart

/-! At every point in the lifted family over the open of separation,
at most one of the four coefficients can vanish in an arbitrary frame. -/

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

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "o" => IsLocalRing.closedPoint ℂ

variable {k l : ℕ} {z : Point (pt R)}

def Avoid {d e : ℕ} (v : actualStablePowerPiece G d) (w : actualStablePowerPiece G e)
    (t : Point G.prestable.curve)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size) : Prop :=
  reading G v i t ≠ 0 ∨ reading G w i t ≠ 0

theorem avoid_of_separated {e : ℕ} {v : actualStablePowerPiece G d}
    {w : actualStablePowerPiece G e}
    (hi : inFrame G t i) (ht : t ≫ G.prestable.projection = z)
    (h : z o ∈ separatedOpen v w) : Avoid v w t i := by
  by_contra hn
  have ha : reading G v i t = 0 := by
    by_contra hu
    exact hn (Or.inl hu)
  have hb : reading G w i t = 0 := by
    by_contra hu
    exact hn (Or.inr hu)
  apply h
  exact ⟨t o, ⟨(reading_zero v hi).mp ha,(reading_zero w hi).mp hb⟩,
    congrArg (fun y : Point (pt R) => y o) ht⟩

structure Distinct (L : Terms G k l) (t : Point G.prestable.curve)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size) : Prop where
  first : Avoid (main L).cubic (main L).quad t i
  second : Avoid (other L).cubic (other L).quad t i
  cc : Avoid (main L).cubic (other L).cubic t i
  cq : Avoid (main L).cubic (other L).quad t i
  qc : Avoid (main L).quad (other L).cubic t i
  qq : Avoid (main L).quad (other L).quad t i

theorem distinct_of_apart {L : Terms G k l} (hi : inFrame G t i)
    (ht : t ≫ G.prestable.projection = z) (h : z o ∈ apartLocus L) : Distinct L t i := by
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  exact ⟨avoid_of_separated hi ht h₁,avoid_of_separated hi ht h₂,
    avoid_of_separated hi ht h₃,avoid_of_separated hi ht h₄,
    avoid_of_separated hi ht h₅,avoid_of_separated hi ht h₆⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
