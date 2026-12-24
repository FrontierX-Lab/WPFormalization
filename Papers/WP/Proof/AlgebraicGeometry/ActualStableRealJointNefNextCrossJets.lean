import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossMiddle

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

variable (P : PsiTheory) {g N : ℕ} {w : ℕ → ℝ}

def CrossD (g : ℕ) : Prop :=
  ∀ h, 1 ≤ h → h < g → ∀ v, 2 ≤ v →
    -12 * projectedB P h (v + 1) ≤ projectedD P h v ∧
      projectedD P h v ≤ 24 * projectedB P h (v + 1)

def CrossC (g : ℕ) : Prop :=
  ∀ h, 1 ≤ h → h + 1 < g → ∀ v, 2 ≤ v →
    0 ≤ projectedC P h v ∧ projectedC P h v ≤ 16 / 3 * Progression.W P (h + 1) v

def crossDB (g N : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Finset.Icc 2 (N - 2), w i * jetDB P g (N - i) i

def crossCC (g N : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Finset.Icc 2 (N - 2), w i * jetCC P g i (N - i)

theorem crossDB_expand (hg : 30 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossDB P g N w = ∑ h ∈ Finset.Icc 1 (g - 1),
      crossDiag N w (projectedB P h) (projectedD P (g - h)) := by
  unfold crossDB crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [jetDB_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem crossCC_expand (hg : 30 ≤ g) (N : ℕ) (w : ℕ → ℝ) :
    crossCC P g N w = ∑ h ∈ Finset.Icc 2 (g - 1),
      crossDiag N w (projectedC P (h - 1)) (projectedC P (g - h)) := by
  unfold crossCC crossDiag
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [jetCC_middle P hg hi.1 (by omega : 2 ≤ N - i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem crossDB_mirror (N g : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 2 (N - 2), w i * jetDB P g i (N - i)) =
      crossDB P g N (fun i => w (N - i)) := by
  have hi (i : ℕ) (hi : i ∈ Finset.Icc 2 (N - 2)) : N - i ∈ Finset.Icc 2 (N - 2) := by
    simp only [Finset.mem_Icc] at *
    omega
  have he (i : ℕ) (hi : i ∈ Finset.Icc 2 (N - 2)) : N - (N - i) = i := by
    rw [Finset.mem_Icc] at hi
    omega
  refine Finset.sum_nbij' (fun i => N - i) (fun i => N - i) hi hi he he fun i hi' => ?_
  simp only [he i hi']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
