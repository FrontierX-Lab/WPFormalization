import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighCapProbe

/-! Tensor interpolation on the actual box integrals of divided monomials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

open JointCap

variable {d m n g : ℕ}

def lengths (e : Fin m ↪ Fin n) (j : Fin m → Fin (d + 1)) :=
  momentLabels e (fun i => node (j i))

def grid (e : Fin m ↪ Fin n) (f : (Fin n → ℝ) → ℝ) (j : Fin m → Fin (d + 1)) :=
  boxIntegral f (lengths e j) 0

theorem grid_sum (e : Fin m ↪ Fin n) (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ)
    (j : Fin m → Fin (d + 1)) :
    grid e (fun L => ∑ r ∈ S, c r * lengthPower r L) j =
      ∑ r ∈ S, grid e (fun L => c r * lengthPower r L) j := by
  have hc (r : Fin n → ℕ) : Continuous (fun L => c r * lengthPower r L) := by
    unfold lengthPower momentPower
    fun_prop
  suffices ∀ (q : List (Fin n × ℝ)) L,
      boxIntegral (fun y => ∑ r ∈ S, c r * lengthPower r y) q L =
      ∑ r ∈ S, boxIntegral (fun y => c r * lengthPower r y) q L from this (lengths e j) 0
  intro q L
  induction q generalizing L with
  | nil => rfl
  | cons a q ih =>
    simp_rw [boxIntegral,ih,Finset.mul_sum]
    refine intervalIntegral.integral_finsetSum fun r _ => ?_
    have he : Continuous (fun x : ℝ => update L a.1 x) :=
      (cont_update a.1).comp (continuous_const.prodMk continuous_id)
    exact (continuous_id.mul ((box_cont (hc r) q).comp he)).intervalIntegrable _ _

theorem sample_grid_term (e : Fin m ↪ Fin n) (k : Fin m → ℕ) (r : Fin n → ℕ)
    (hr : ∀ i, r i + 1 ≤ d) (c : ℝ) :
    sample d k (grid e (fun L => c * lengthPower r L)) =
      c * axisOutside e r * ∏ i, if r (e i) = k i then (-1 : ℝ) ^ k i else 0 := by
  refine Eq.trans (congrArg (sample d k) ?_)
    (sample_monomial k (fun i => r (e i)) (fun i => hr (e i)) (c * axisOutside e r))
  funext j
  exact box_axis_power e r c (z := fun i => node (j i)) (fun i => Nat.cast_nonneg _)

theorem sample_grid_sum (e : Fin m ↪ Fin n) (k : Fin m → ℕ)
    (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ)
    (hd : ∀ r ∈ S, ∀ i, r i + 1 ≤ d) :
    sample d k (grid e (fun L => ∑ r ∈ S, c r * lengthPower r L)) =
      ∑ r ∈ S, c r * axisOutside e r *
        ∏ i, if r (e i) = k i then (-1 : ℝ) ^ k i else 0 := by
  have h := funext (grid_sum (d := d) e S c)
  rw [h,sample_sum]
  exact Finset.sum_congr rfl fun r hr => sample_grid_term e k r (hd r hr) (c r)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.HighCap
