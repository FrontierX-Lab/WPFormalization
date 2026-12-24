import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakAngular

/-! The mixed angular primitive has horizontal differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


def crossed (Q B T : Alt d 2) : (j : ℕ) → Alt d (2 * j + 1 + 1)
  | 0 => W 0 2 (power Q 0) T
  | j+1 => W (2 * j + 1 + 1) 2 (crossed Q B T j) B +
    W (2 * (j + 1)) 2 (power Q (j + 1)) T

theorem crossed_pull (L : E →L[ℝ] E) (Q B T : Alt d 2) (j : ℕ) :
    crossed (Q.compContinuousLinearMap L) (B.compContinuousLinearMap L)
      (T.compContinuousLinearMap L) j = (crossed Q B T j).compContinuousLinearMap L := by
  induction j with
  | zero =>
    rw [crossed, power_pullback, actualRealContinuousWedge_compContinuousLinearMap]
    rfl
  | succ j ih =>
    rw [crossed, ih, actualRealContinuousWedge_compContinuousLinearMap, power_pullback,
      actualRealContinuousWedge_compContinuousLinearMap, crossed]
    exact (_root_.map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (F := ℝ) (ι := Fin (2 * (j + 1) + 1 + 1)) L) _ _).symm

theorem null_shift {τ : E} {Q : Alt d 2} (h : ∀ v, Q ![τ, v] = 0) (u : E →L[ℝ] ℝ) :
    Q.compContinuousLinearMap (shift u τ) = Q :=
  shift_two u 0 τ Q rfl (fun v _ => h v) (.id ℝ E) (fun _ => rfl)

open ComplexEtale.Collision

theorem crossed_zero (Q B T : Alt (d + 1) 2) {τ : RealModel (d + 1)} (hτ : τ ≠ 0)
    (hQ : ∀ v, Q ![τ, v] = 0) (hB : ∀ v, B ![τ, v] = 0) (hT : ∀ v, T ![τ, v] = 0) :
    crossed Q B T d = 0 := by
  obtain ⟨u, hu⟩ := shear_zero τ hτ
  have hp := crossed_pull (shift u τ) Q B T d
  rw [null_shift hQ, null_shift hB, null_shift hT] at hp
  let F : Alt (d + 1) (2 * (d + 1)) := crossed Q B T d
  have he := top_zero (d := d + 1) F _ hu hp.symm
  change F = 0
  conv_lhs => rw [FibreCharts.top_tensor F]
  rw [he, zero_smul]

variable {x : RealModel d} {θ : RealModel d → Alt d 1} {Q B T : RealModel d → Alt d 2}

theorem Differentials.crossed (hQ : Differentials Q 0 x) (hB : Differentials B 0 x)
    (hθ : Differentials θ T x) (j : ℕ) :
    Differentials (fun y => transgress (Q y) (B y - Q y) (θ y) j)
      (fun y => Weak.crossed (Q y) (B y) (T y) j) x := by
  induction j with
  | zero => exact (hQ.power_closed 0).wedge_even hθ
  | succ j ih =>
    refine ((ih.wedge_right hB).add ((hQ.power_closed (j + 1)).wedge_even hθ)).congr
      ?_ EventuallyEq.rfl
    filter_upwards with y
    rw [transgress, add_sub_cancel]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
