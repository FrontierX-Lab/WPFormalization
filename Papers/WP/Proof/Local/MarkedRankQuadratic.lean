import Papers.WP.Proof.Local.MarkedRankRatio

/-! Uniform Gaussian test comparison on the original path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

def gaussFactor (v : ℝ) : ℝ := Real.exp (-(max 0 v / 2))

theorem gaussFactor_bound (v : ℝ) : |gaussFactor v| ≤ 1 := by
  rw [gaussFactor,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem gaussFactor_lip (u v : ℝ) : |gaussFactor u - gaussFactor v| ≤ |u - v| := by
  have aux (x y : ℝ) : gaussFactor x - gaussFactor y ≤ |x - y| := by
    let a := -(max 0 x / 2)
    let b := -(max 0 y / 2)
    have h1 : Real.exp a * (b-a+1) ≤ Real.exp b := by
      simpa [← Real.exp_add] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    have h2 : a - b ≤ |x-y| := by
      dsimp [a,b]
      cases le_total 0 x <;> cases le_total 0 y <;>
        simp_all only [max_eq_left,max_eq_right] <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]
    calc
      _ ≤ Real.exp a * (a-b) := by change Real.exp a - Real.exp b ≤ _; linarith
      _ ≤ Real.exp a * |x-y| := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by dsimp [a]; exact neg_nonpos.mpr (by positivity)))
  exact abs_sub_le_iff.mpr ⟨aux u v,(aux v u).trans_eq (abs_sub_comm _ _)⟩

variable {J : Type} [Fintype J]

def rankQuad (b : J → ℝ) (x : J → I) (N : ℕ) (w : Word) :=
  quadratic (rankWeight b N) (sharedKernel (fun j => ranked w (index w (x j))))

theorem rankQuad_eq (b : J → ℝ) (x : J → I) (N : ℕ) (t : FiniteTree) :
    rankQuad b x N (ordinaryMarkedWordReadout t) =
      quadratic b (fun j k => varianceRatio * physicalKernel N t (x j) (x k)) := by
  unfold rankQuad quadratic
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [rankWeight_product]
  have hp := mean_pos
  unfold varianceRatio physicalKernel overlap sharedKernel
  dsimp only
  field_simp

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
