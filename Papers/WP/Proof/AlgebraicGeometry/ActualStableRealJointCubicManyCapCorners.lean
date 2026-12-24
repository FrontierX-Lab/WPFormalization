import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapLabels

/-! Independent corner differences and their derivatives in the outer length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

def tail (f : Fin (m + 1) → ℝ) (j : Fin m) : ℝ := f j.succ

def rest (e : Fin (m + 1) ↪ Fin n) : Fin m ↪ Fin n :=
  ⟨fun i => e i.succ, e.injective.comp (Fin.succ_injective m)⟩

def labels (e : Fin m ↪ Fin n) (R : Fin m → ℝ) :=
  List.ofFn fun i => (e i,R i)

theorem labels_succ (e : Fin (m + 1) ↪ Fin n) (R : Fin (m + 1) → ℝ) :
    labels e R = (e 0,R 0) :: labels (rest e) (tail R) := by
  rw [labels,List.ofFn_succ]
  rfl

def corners : {m : ℕ} → (Fin m → ℝ) → ((Fin m → ℝ) → ℝ) → ℝ
  | 0, _, F => F 0
  | _ + 1, R, F => corners (tail R) fun z =>
      F (Fin.cons (α := fun _ => ℝ) 0 z) - F (Fin.cons (α := fun _ => ℝ) (R 0 ^ 2 / 2) z)

theorem corners_zero (R : Fin m → ℝ) : corners R (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [corners]
    simp only [sub_zero]
    exact ih _

theorem corners_deriv (R : Fin m → ℝ) (f : ℝ → (Fin m → ℝ) → ℝ)
    (u : (Fin m → ℝ) → ℝ) (x : ℝ) (h : ∀ v, HasDerivAt (fun y => f y v) (x * u v) x) :
    HasDerivAt (fun y => corners R (f y)) (x * corners R u) x := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    simp only [corners]
    apply ih
    intro v
    rw [mul_sub]
    exact (h _).sub (h _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
