import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFunction

/-! Direct holomorphic reading of a homogeneous equation along
a coordinate disk of the stable complex curve. -/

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

theorem section_exists (D : Cut F d u) : ∃ s : Split.Sections F d, E d s = D.eqn := by
  obtain ⟨s,hs⟩ := D.grade
  exact ⟨s,hs⟩

def coeff (j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size)
    (D : Cut F d u) := T.readOn ((section_exists D).choose.val j)

theorem coeff_analytic {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) T.r)
    (hj : ⊤ ≤ T.point z ⁻¹ᵁ dom j) (D : Cut F d u) :
    AnalyticAt ℂ (coeff T j D) z :=
  T.analytic_readOn _ hz hj

theorem coeff_read (h : ⊤ ≤ A.point ⁻¹ᵁ dom j) {z : ℂ} (he : T.point z = A.point)
    (C : Cut F e v) : coeff T j C z = A.read h C.eqn := by
  have hj : ⊤ ≤ T.point z ⁻¹ᵁ dom j := he.symm ▸ h
  refine Eq.trans ?_ (congrArg (A.read h) (section_exists C).choose_spec)
  rw [coeff,T.readOn_eq _ hj,Place.read,Split.eval_of]
  have heval : actualMarkedOpenEvaluation (T.point z) (dom j) hj =
      actualMarkedOpenEvaluation A.point (dom j) h := by
    simp only [he]
  rw [heval]
  rfl

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
