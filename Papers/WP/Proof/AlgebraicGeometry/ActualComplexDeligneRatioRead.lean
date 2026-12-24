import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointRatio

/-! Cancellation of an arbitrary common frame scale in the actual fibre coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

open Forget.Fibre Forget Clutch.Contract StableMarkedFamilyOver
open FibreIntegral Metric

variable {r e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {V : Pieces Y r} {U : Pieces Z e}
    {π : Projection (stableSystem hr) U V}
variable {D : Cut F d u} {S : System π F}
local notation "dom" => Split.W (Split.opens F)
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F

open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

local notation "O" => Split.opens F
local notation "U₀" => Split.units F
local notation "p₀" => IsLocalRing.closedPoint ℂ
variable {T : Forget.Fibre.Disk F.prestable.projection}
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size} {z : ℂ}

theorem Place.ratio_read {i : Fin u} (A : Place D i) (h : inFrame F A.point j)
    (hr : 2 < 2 * g + n) {c : ℂ} (hn : c ≠ 0) (p q : Data x k l)
    {p₁ p₂ q₁ q₂ : ℂ}
    (h₁ : p₁ = c ^ 3 * Vanishing.reading F ⟨p.cubic.eqn, p.cubic.grade⟩ j A.point)
    (h₂ : p₂ = c ^ 2 * Vanishing.reading F ⟨p.quad.eqn, p.quad.grade⟩ j A.point)
    (h₃ : q₁ = c ^ 3 * Vanishing.reading F ⟨q.cubic.eqn, q.cubic.grade⟩ j A.point)
    (h₄ : q₂ = c ^ 2 * Vanishing.reading F ⟨q.quad.eqn, q.quad.grade⟩ j A.point) :
    p₁ / p₂ / (q₁ / q₂) = relative p q D i := by
  rw [h₁,h₂,h₃,h₄,A.reading_eq h p.cubic,A.reading_eq h p.quad,A.reading_eq h q.cubic,
    A.reading_eq h q.quad]
  exact A.scaled_ratio h hr hn p q

theorem Place.nonzero_read {i : Fin u} (A : Place D i) (h : inFrame F A.point j)
    (hr : 2 < 2 * g + n) {c : ℂ} (hn : c ≠ 0) {C : Cut F e v} (he : 2 ≤ e)
    (ha : Apart D C) {p : ℂ}
    (hp : p = c ^ e * Vanishing.reading F ⟨C.eqn, C.grade⟩ j A.point) :
    p ≠ 0 := by
  rw [hp,A.reading_eq h C]
  exact mul_ne_zero (pow_ne_zero _ hn) (A.eval_ne h.inside hr he ha)

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
