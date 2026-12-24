import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowSmoothSites

/-! The divisor support on every fibre is the restriction of a fixed algebraic closed set. -/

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
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base) [IsOpenImmersion p]
    {z : Point (pt B)} (hz : z ≫ p = (P j).coordinates.point x)

local notation "G" => cartesianStableFamily base p

include hz in
theorem support_iff (hr : 2 < 2 * g + n)
    {a b : ℕ} (v : actualStablePowerPiece G a) (A : Cut (C₀) a b)
    (hv : specializeAt base p z hz v.val = A.eqn)
    (ha : 0 < a) (X₀ : Triple (C₀)) (hg : Good A) (ht : Evaluation.Geometric A)
    {t : Point (C₀).prestable.curve} (h₀ : t ≫ (C₀).prestable.projection = 𝟙 _)
    {s : Point (G).prestable.curve}
    (hs : s ≫ pullback.fst π p = t ≫ pullback.fst π ((P j).coordinates.point x)) :
    t ∈ Evaluation.support A ↔ s o ∈ (ideal G v).support := by
  obtain ⟨r,hi⟩ := inFrame.exists_at G s
  obtain ⟨l,hl⟩ := inFrame.exists_at (C₀) t
  obtain ⟨c,hc,h⟩ := point_comparison base p z hz hs hi hl
  rw [← reading_zero v hi]
  constructor
  · rintro ⟨i,E,rfl⟩
    have he := h v A hv
    rw [E.reading_eq hl A,E.eqn_zero hl.inside ha] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hc)
  intro hn
  apply Evaluation.support_of_read_zero X₀ hr hg ha ht h₀ hl
  rw [h v A hv,hn,mul_zero]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
