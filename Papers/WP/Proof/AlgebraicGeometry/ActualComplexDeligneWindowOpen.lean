import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSupportIff

/-! An algebraic neighbourhood excluding the four divisors and the marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

open Deligne Deligne.Symbol Moving

variable {j : Index Y} {x : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
local notation "C₀" => Pieces.curve P j x
local notation "o" => IsLocalRing.closedPoint ℂ

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
variable {B : Type} [CommRing B]
variable {x₀ : Model d} (D : Symbol.Germ B (k₀ j) (P j).coordinates x₀)
local notation "G" => cartesianStableFamily base D.p


def outsideMarks (F₀ : StableMarkedCurveFamily (P.family j).base g n) :
    F₀.prestable.curve.Opens :=
  ⟨(⋃ i, Set.range (F₀.prestable.marks i))ᶜ, by
    rw [isOpen_compl_iff]
    apply isClosed_iUnion_of_finite
    intro i
    let _ := F₀.prestable.proper
    have : IsClosedImmersion (F₀.prestable.marks i ≫ F₀.prestable.projection) := by
      rw [F₀.prestable.section_eq]
      infer_instance
    let _ : IsClosedImmersion (F₀.prestable.marks i) :=
      IsClosedImmersion.of_comp _ F₀.prestable.projection
    exact (F₀.prestable.marks i).isClosedEmbedding.isClosed_range⟩

def divOpen : (G).prestable.curve.Opens :=
  let L := D.seed.terms
  (ideal G (main L).cubic).support.compl ⊓ (ideal G (main L).quad).support.compl ⊓
    (ideal G (other L).cubic).support.compl ⊓ (ideal G (other L).quad).support.compl

def windowOpen : (base).prestable.curve.Opens := by
  let _ := D.open_map
  exact ⟨pullback.fst π D.p '' (divOpen D : Set (G).prestable.curve),
    (pullback.fst π D.p).isOpenEmbedding.isOpenMap _ (divOpen D).isOpen⟩ ⊓
    outsideMarks (P := P) (j := j) base

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
