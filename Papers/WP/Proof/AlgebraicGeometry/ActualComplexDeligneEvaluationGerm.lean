import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationUnit

/-! Disk representations of the exact relative evaluations. The
radius can be chosen inside any prescribed neighbourhood on which
the two metric expressions and the selected centre are unaltered. -/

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

open Metric
variable (T : Forget.Fibre.Disk F.prestable.projection)

theorem choose_radius (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n)
    (he : T.point 0 = A.point) (hp : Apart p.cubic D) (hq : Apart p.quad D)
    (hb : Apart b.cubic D) (hc : Apart b.quad D)
    {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝 (0 : ℂ), P w) :
    ∃ B : Disk (relative p b D i), B.unit = ratio p b T j ∧ B.radius ≤ T.r ∧
      ∀ w ∈ closedBall (0 : ℂ) B.radius, P w := by
  obtain ⟨hf,hn⟩ := unit_at A p b T h hr he hp hq hb hc
  obtain ⟨r,hr',hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually_analyticAt.and ((hf.continuousAt.eventually_ne hn).and hP))
  let R := min r T.r
  have hl := closedBall_subset_closedBall (x := (0 : ℂ)) (min_le_left r T.r)
  exact ⟨⟨R,lt_min hr' T.pos,ratio p b T j,fun _ hw => (hs (hl hw)).1,
    fun _ hw => (hs (hl hw)).2.1,center A p b T h hr he⟩,rfl,min_le_right _ _,
    fun _ hw => (hs (hl hw)).2.2⟩

theorem difference (z : ℂ) (hf : rational p T j z ≠ 0) (hg : rational b T j z ≠ 0)
    (m : ℝ) :
    m + Real.log (Complex.normSq (rational p T j z)) -
        (m + Real.log (Complex.normSq (rational b T j z))) =
      Real.log (Complex.normSq (ratio p b T j z)) := by
  rw [add_sub_add_left_eq_sub,ratio,Complex.normSq_div,
    Real.log_div (Complex.normSq_pos.mpr hf).ne' (Complex.normSq_pos.mpr hg).ne']

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
