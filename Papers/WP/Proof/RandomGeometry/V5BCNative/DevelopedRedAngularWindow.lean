import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The angular area of a clipped ordered red window is the sum of
its interior corner contributions up to one endpoint error. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped BigOperators

namespace WP.V5.Brownian.BC

/-- The actual arc increments telescope into the interior corner jumps
and the two clipped endpoints. The endpoints need not be vertices. -/
theorem contour_red_window_angular_sum (k : ℕ) (left right : Fin (k+1) → ℝ) :
    (∑ j, (right j-left j)) =
      right (Fin.last k)-left 0 + ∑ j : Fin k, (right j.castSucc-left j.succ) := by
  simp only [Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc right, Fin.sum_univ_succ left]
  ring

/-- Any clipping of the first and last red arcs costs at most π in angular
area. This includes ideal endpoints at angles −π/2 and π/2. -/
theorem contour_red_window_angular_endpoint_error (k : ℕ) (left right : Fin (k+1) → ℝ)
    (hLeft : left 0 ∈ Icc (-Real.pi/2) (Real.pi/2))
    (hRight : right (Fin.last k) ∈ Icc (-Real.pi/2) (Real.pi/2)) :
    |(∑ j, (right j-left j)) - ∑ j : Fin k, (right j.castSucc-left j.succ)| ≤ Real.pi := by
  rw [contour_red_window_angular_sum, add_sub_cancel_right, abs_le]
  exact ⟨by linarith only [hRight.1,hLeft.2], by linarith only [hRight.2,hLeft.1]⟩

/-- For a clipped red window, complete visits each carry angular mass π.
After normalization by the original area `2πN`, this gives a lower bound
by the normalized clock, up to the count deficit and one clipped endpoint. -/
theorem contour_red_window_area_clock_lower {V : Type*} [DecidableEq V]
    (N k : ℕ) (hN : 0 < N) (left right : Fin (k+1) → ℝ)
    (hLeft : left 0 ∈ Icc (-Real.pi/2) (Real.pi/2))
    (hRight : right (Fin.last k) ∈ Icc (-Real.pi/2) (Real.pi/2))
    (vertex : Fin k → V) (complete : Finset V)
    (hComplete : complete ⊆ Finset.univ.image vertex)
    (hWeight : ∀ j : Fin k, 0 ≤ right j.castSucc-left j.succ)
    (hFull : ∀ v ∈ complete,
      Real.pi ≤ ∑ j ∈ Finset.univ.filter (fun j => vertex j = v), (right j.castSucc-left j.succ))
    (clock err : ℝ) (hCount : 2*(N : ℝ)*clock ≤ (complete.card : ℝ)+err) :
    clock - (1+err)/(2*(N : ℝ)) ≤ (∑ j, (right j-left j)) / (2*Real.pi*(N : ℝ)) := by
  let A := ∑ j, (right j-left j)
  let weight (j : Fin k) := right j.castSucc-left j.succ
  let T := ∑ j, weight j
  let D := 2*Real.pi*(N : ℝ)
  let seen := Finset.univ.image vertex
  let W (v : V) := ∑ j ∈ Finset.univ.filter (fun j => vertex j = v), weight j
  have hD : 0 < D := by dsimp [D]; positivity
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hEnd : -Real.pi ≤ A-T :=
    (abs_le.mp (contour_red_window_angular_endpoint_error k left right hLeft hRight)).1
  have hSum : (∑ v ∈ seen, W v) = T :=
    Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image.mpr ⟨j,hj,rfl⟩) weight
  have hTurn : Real.pi*(complete.card : ℝ) ≤ T := by
    rw [← hSum]
    calc
      Real.pi*(complete.card : ℝ) = ∑ _v ∈ complete, Real.pi := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ v ∈ complete, W v := Finset.sum_le_sum hFull
      _ ≤ ∑ v ∈ seen, W v :=
        Finset.sum_le_sum_of_subset_of_nonneg hComplete
          (fun v _ _ => Finset.sum_nonneg (fun j _ => hWeight j))
  have hCount' := mul_le_mul_of_nonneg_left hCount Real.pi_pos.le
  have hRaw : D*clock - Real.pi*(1+err) ≤ A := by
    dsimp only [D]
    nlinarith only [hEnd,hTurn,hCount']
  have hScale : (1+err)/(2*(N : ℝ))*D = Real.pi*(1+err) := by
    dsimp only [D]
    field_simp [hN']
  change clock-(1+err)/(2*(N : ℝ)) ≤ A/D
  apply (le_div_iff₀ hD).mpr
  rw [sub_mul,hScale,mul_comm clock]
  exact hRaw

end WP.V5.Brownian.BC
