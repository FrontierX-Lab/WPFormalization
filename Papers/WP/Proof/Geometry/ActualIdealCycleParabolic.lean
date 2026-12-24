import Papers.WP.Proof.Geometry.ActualIdealCycleAdvance
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- Genuine signed normal form of EVERY integer power, including negative periods and
negative SL representatives. The existing centralizer and true horizontal-action lemmas
identify the actual parameter n*q, without a new matrix classification assumption. -/
theorem signed_inFrame_zpow (P A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (n : ℤ) :
    inFrame P (A^n) = unipotent ((n : ℝ)*q) ∨
      inFrame P (A^n) = -unipotent ((n : ℝ)*q) :=
  signed_inFrame_zpow_in_cusp_frame P A q hq hform n

theorem abs_trace_zpow_of_signed_frame (P A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (n : ℤ) :
    |Matrix.trace (A^n).val| = 2 := by
  have hh := signed_unipotent_abs_trace (inFrame P (A^n)) ((n : ℝ)*q)
    (signed_inFrame_zpow P A q hq hform n)
  rwa [trace_inFrame] at hh

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Nontriviality is now proved for every original norm-one vertex on the same actual
core-centered polygon; no cusp frame or nontrivial holonomy is an extra input. -/
theorem actualIdealCycle_word_ne_one (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) ≠ 1 := by
  obtain ⟨_, _, P, _, _, _, hpole⟩ := exists_actual_ideal_vertex_cusp Γ hf o ho F hD i hi
  exact actualIdealCycle_word_ne_one_of_frame Γ hf o F hD i P hpole

/-- Every original ideal cycle has a nontrivial ACTUAL parabolic holonomy in the same
constructed primitive cusp stabilizer, with a nonzero signed horizontal shift. No ideal
Γ-orbit exhaustiveness, primitive holonomy, |n|=1 or horocycle tiling is assumed. -/
theorem exists_actual_ideal_cycle_parabolic_holonomy (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (hi : ‖orderedDirichletVertex Γ o F hD i‖ = 1) :
    ∃ γ ∈ finiteMeetingPrimitiveLifts Γ hf o ho, ∃ (P : SL(2, ℝ)) (q : ℝ) (n : ℤ),
      q ≠ 0 ∧ n ≠ 0 ∧ (n : ℝ)*q ≠ 0 ∧
      (inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) ∧
      orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∧
      actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) = γ^n ∧
      (inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
          unipotent ((n : ℝ)*q) ∨
        inFrame P (actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i)) =
          -unipotent ((n : ℝ)*q)) ∧
      actualVertexWord Γ hf o F hD i (actualVertexPeriod Γ hf o F hD i) ≠ 1 ∧
      |Matrix.trace (actualVertexWord Γ hf o F hD i
        (actualVertexPeriod Γ hf o F hD i) : SL(2, ℝ)).val| = 2 := by
  obtain ⟨γ, hγF, P, q, hq, hform, hpole, _, _, n, hn⟩ :=
    exists_actual_ideal_vertex_cusp_holonomy_strip Γ hf o ho F hD i hi
  have hword := actualIdealCycle_word_ne_one_of_frame Γ hf o F hD i P hpole
  have hn0 : n ≠ 0 := by
    intro he
    apply hword
    simpa only [he, zpow_zero] using hn
  have hnq : (n : ℝ)*q ≠ 0 := mul_ne_zero (by exact_mod_cast hn0) hq
  refine ⟨γ, hγF, P, q, n, hq, hn0, hnq, hform, hpole, hn, ?_, hword, ?_⟩
  · rw [hn, Subgroup.coe_zpow]
    exact signed_inFrame_zpow P γ q hq hform n
  · rw [hn, Subgroup.coe_zpow]
    exact abs_trace_zpow_of_signed_frame P γ q hq hform n

end WP.Geometry.HyperbolicDirichlet
