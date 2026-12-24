import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameAlong
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameDirect
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCoeff

/-! Read the log line comparison in disk coordinates to all powers simultaneously. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
open Deligne.Coefficients

local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G

variable {H : StableMarkedCurveFamily (pt ℂ) g n}
    (f : H.prestable.curve ⟶ G.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (actualStableCanonicalLogarithmicLine_arbitraryBase G) ≅
      actualStableCanonicalLogarithmicLine_arbitraryBase H)
    (D : Forget.Fibre.Disk H.prestable.projection)
    (i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size)
    (j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase H).size)
local notation "B" => actualStableLogarithmicFiniteFrames_arbitraryBase H
open Metric Pieces.Moving

def diskUnit : ℂ → ℂ :=
  let V := (f) ⁻¹ᵁ (charts G i) ⊓ charts H j
  let w := Coefficients.multiplier (charts G) (A).frame (f) (b) (A).covers
    (charts H) (B).frame (i := i) (j := j) (V := V) le_rfl inf_le_left inf_le_right
  D.readOn (w : Γ((H).prestable.curve,V))

variable {i j} {x : ℂ}

theorem diskUnit_at (hi : inFrame G (D.point x ≫ (f)) i) (hj : inFrame H (D.point x) j) :
    diskUnit f b D i j x = (lineUnit (f) (b) hi hj : ℂ) := by
  unfold diskUnit
  have h : ⊤ ≤ D.point x ⁻¹ᵁ (f ⁻¹ᵁ (charts G i) ⊓ charts H j) := fun _ h => ⟨hi h,hj h⟩
  exact D.readOn_eq _ h

theorem diskUnit_regular (hx : x ∈ closedBall (0 : ℂ) D.r)
    (hi : inFrame G (D.point x ≫ (f)) i) (hj : inFrame H (D.point x) j) :
    AnalyticAt ℂ (diskUnit f b D i j) x ∧ diskUnit f b D i j x ≠ 0 := by
  refine ⟨?_,(diskUnit_at f b D hi hj).symm ▸ (lineUnit (f) (b) hi hj).ne_zero⟩
  unfold diskUnit
  have h : ⊤ ≤ D.point x ⁻¹ᵁ (f ⁻¹ᵁ (charts G i) ⊓ charts H j) := fun _ h => ⟨hi h,hj h⟩
  exact D.analytic_readOn _ hx h

theorem disk_coeff_along {u : ℕ} (hi : inFrame G (D.point x ≫ (f)) i)
    (hj : inFrame H (D.point x) j) (v : actualStablePowerPiece G d)
    (C : Symbol.Cut H d u) (h : actualRankOneSectionRing_pullbackToFrames (charts G)
      (A).frame f b (A).covers (charts H) (B).frame (B).covers v.val = C.eqn) :
    Evaluation.coeff D j C x =
      diskUnit f b D i j x ^ d * reading G v i (D.point x ≫ (f)) := by
  rw [coeff_onDisk C hj,diskUnit_at f b D hi hj]
  exact reading_along (f) (b) hi hj v ⟨C.eqn,C.grade⟩ h

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
