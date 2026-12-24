import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowMatch

/-! Pointwise frame readings recover the prescribed relative evaluation. -/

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

theorem Place.reading_eq {i : Fin u} (A : Place D i) (h : inFrame F A.point j)
    (C : Cut F e v) : Vanishing.reading F ⟨C.eqn, C.grade⟩ j A.point =
      A.read h.inside C.eqn := by
  have he : readSection F (d := e) ⟨C.eqn, C.grade⟩ = (section_exists C).choose :=
    section_of F (section_exists C).choose_spec
  refine Eq.trans ?_ (congrArg (A.read h.inside) (section_exists C).choose_spec)
  rw [Vanishing.reading,he,Patch.reading_eq _ h.inside,Place.read,Split.eval_of]
  rfl

theorem Place.scaled_ratio {i : Fin u} (A : Place D i) (h : inFrame F A.point j)
    (hr : 2 < 2 * g + n) {c : ℂ} (hn : c ≠ 0)
    (p q : Data x k l) :
    c ^ 3 * A.read h.inside p.cubic.eqn / (c ^ 2 * A.read h.inside p.quad.eqn) /
      (c ^ 3 * A.read h.inside q.cubic.eqn / (c ^ 2 * A.read h.inside q.quad.eqn)) =
      relative p q D i := by
  rw [div_div_div_comm,mul_div_mul_left _ _ (pow_ne_zero 3 hn),
    mul_div_mul_left _ _ (pow_ne_zero 2 hn),div_div_div_comm]
  exact A.relative_eq p q h.inside hr

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
