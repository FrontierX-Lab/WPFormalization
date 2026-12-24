import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationDisk

/-! A ratio of two meromorphic logarithmic sections gives an actual
holomorphic unit on a disk at every point of the auxiliary cut. -/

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

def rational (j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size)
    (z : ℂ) := coeff T j p.cubic z / coeff T j p.quad z

def ratio (j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size)
    (z : ℂ) := rational p T j z / rational b T j z

theorem center (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n)
    (he : T.point 0 = A.point) : ratio p b T j 0 = relative p b D i := by
  unfold ratio rational
  rw [coeff_read A T h he, coeff_read A T h he, coeff_read A T h he, coeff_read A T h he]
  exact A.relative_eq p b h hr

theorem regular (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n)
    (he : T.point 0 = A.point) (hp : Apart p.cubic D) (hq : Apart p.quad D) :
    AnalyticAt ℂ (rational p T j) 0 ∧ rational p T j 0 ≠ 0 := by
  have hj : ⊤ ≤ T.point 0 ⁻¹ᵁ dom j := he.symm ▸ h
  have hk := mem_closedBall_self (x := (0 : ℂ)) T.pos.le
  have hc : coeff T j p.cubic 0 ≠ 0 := by
    rw [coeff_read A T h he]
    exact A.eval_ne h hr (by decide) ⟨hp.right,hp.left⟩
  have hb : coeff T j p.quad 0 ≠ 0 := by
    rw [coeff_read A T h he]
    exact A.eval_ne h hr le_rfl ⟨hq.right,hq.left⟩
  exact ⟨(coeff_analytic T hk hj p.cubic).div (coeff_analytic T hk hj p.quad) hb,
    div_ne_zero hc hb⟩

theorem unit_at (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) (hr : 2 < 2 * g + n)
    (he : T.point 0 = A.point) (hp : Apart p.cubic D) (hq : Apart p.quad D)
    (hb : Apart b.cubic D) (hc : Apart b.quad D) :
    AnalyticAt ℂ (ratio p b T j) 0 ∧ ratio p b T j 0 ≠ 0 := by
  obtain ⟨hf,hn⟩ := regular A p T h hr he hp hq
  obtain ⟨hg,hm⟩ := regular A b T h hr he hb hc
  exact ⟨hf.div hg hm,div_ne_zero hn hm⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
