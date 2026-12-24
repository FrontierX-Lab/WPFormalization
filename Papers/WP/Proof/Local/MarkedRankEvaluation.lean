import Papers.WP.Proof.Local.MarkedRankGaussian

/-! The finite-dimensional characteristic function on actual preorder ranks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

def rankPhase (b : J → ℝ) (x : J → I) (N : ℕ) (t : FiniteTree) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, rankWeight b N j *
    (ordinarySpatialCoordinates t).2.2 (index (ordinaryMarkedWordReadout t) (x j)) : ℝ) : ℂ))

theorem measurable_rankPhase (b : J → ℝ) (x : J → I) (N : ℕ) :
    Measurable (rankPhase b x N) := by
  have h (j : J) : Measurable (fun t => (ordinarySpatialCoordinates t).2.2
      (index (ordinaryMarkedWordReadout t) (x j))) := by
    let F (s : Word × FiniteTree) := (ordinarySpatialCoordinates s.2).2.2 (index s.1 (x j))
    have hF : Measurable F := by
      apply measurable_from_prod_countable_right
      intro w
      have ha := (measurable_pi_apply (index w (x j))).comp
        measurable_ordinarySpatialCoordinates.snd.snd
      exact ha
    exact hF.comp (measurable_ordinaryMarkedWordReadout.prodMk measurable_id)
  unfold rankPhase
  exact (measurable_const.mul (Complex.measurable_ofReal.comp
    (Finset.measurable_sum _ fun j _ => measurable_const.mul (h j)))).cexp

theorem rankPhase_norm (b : J → ℝ) (x : J → I) (N : ℕ) (t : FiniteTree) :
    ‖rankPhase b x N t‖ = 1 := by
  rw [rankPhase,Complex.norm_exp]
  simp

def rankTarget (b : J → ℝ) (x : J → I) (f : C(I, ℝ)) : ℂ :=
  gaussFactor (pathQuad b x f)

theorem rankTarget_norm (b : J → ℝ) (x : J → I) (f : C(I, ℝ)) :
    ‖rankTarget b x f‖ ≤ 1 := by
  rw [rankTarget,Complex.norm_real,Real.norm_eq_abs]
  exact gaussFactor_bound _

def wordArity (w : Word) := originalOrdinaryMarkedListArity w.length w

theorem wordArity_eq (t : FiniteTree) :
    wordArity (ordinaryMarkedWordReadout t) = originalOrdinaryTreeArityPath t := rfl

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
