import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationScale

/-! In a single frame the two equations of degrees three and two
pick up separate evaluation scales. Both disappear in the ratio of
two meromorphic logarithmic sections. -/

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

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

variable {i : Fin u} (A : Place D i)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
    {x : Triple F} (p b : Data x k l)

theorem Place.eval_ne (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n) {C : Cut F e v}
    (he : 2 ≤ e) (ha : Apart D C) : A.read h C.eqn ≠ 0 := by
  obtain ⟨c,hc,hs⟩ := A.scale h hr he
  rw [hs _ C.grade]
  exact mul_ne_zero hc (ha.eval_ne i)

private theorem cancel (a b c d s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    s * a / (t * b) / (s * c / (t * d)) = a / b / (c / d) := by
  rw [div_div_div_comm, mul_div_mul_left _ _ hs,mul_div_mul_left _ _ ht,
    div_div_div_comm]

theorem Place.relative_eq (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n) :
    A.read h p.cubic.eqn / A.read h p.quad.eqn /
      (A.read h b.cubic.eqn / A.read h b.quad.eqn) = relative p b D i := by
  obtain ⟨s,hs,cs⟩ := A.scale h hr (e := 3) (by decide)
  obtain ⟨t,ht,ct⟩ := A.scale h hr (e := 2) le_rfl
  rw [cs _ p.cubic.grade,ct _ p.quad.grade,cs _ b.cubic.grade,ct _ b.quad.grade]
  exact cancel _ _ _ _ s t hs ht

theorem Place.eqn_zero (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (he : 0 < d) : A.read h D.eqn = 0 := by
  by_contra hn
  exact A.nonzero h he D.grade hn (D.vanishes i)

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
