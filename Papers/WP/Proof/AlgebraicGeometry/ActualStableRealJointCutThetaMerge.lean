import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaFront
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCoeffLaw

/-! Move the thermal index to the outside; invalid merges contribute zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open Finset

open Leading

theorem merge_beyond (g p : ℕ) (d : List ℕ) (j : ℕ) (hj : j < d.length)
    (l : ℕ) (hl : WP.deficit g (p :: d) < l) :
    (if p + l + d[j]! = 0 then 0 else
      coeff g ((p + l + d[j]! - 1) :: d.eraseIdx j).get) = 0 := by
  rw [← nat_merge g (p+l) d j hj]
  apply entry_excess
  rw [merged_deficit g (p+l) (d.map Int.ofNat) j (by simpa using hj)]
  simp only [WP.PositiveConvolution.signedDeficit,List.length_cons,List.length_map,
    List.sum_cons,WP.sum_map_int]
  rw [WP.deficit,List.length_cons,List.sum_cons,WP.dimension] at hl
  omega

theorem merge_pick_sum (p b m B : ℕ) (hB : p + m + b ≤ B)
    (c : ℕ → ℝ) (hz : ∀ l, m < l →
      (if p + l + b = 0 then 0 else c (p + l + b - 1)) = 0) :
    (∑ k ∈ range (B+1),
      pick b (fun y => pick p (fun x => x * (y * Moments.single k x y))) * c k) =
      ∑ l ∈ range (m+1), kernelWeight l * ((2 * (b : ℝ) + 1) *
        (if p + l + b = 0 then 0 else c (p + l + b - 1))) := by
  let a : ℝ := 2 * (b : ℝ) + 1
  let f (l k : ℕ) := kernelWeight l * (if k+1 = p + l + b then a else 0) * c k
  let s (l : ℕ) := kernelWeight l * (a * (if p + l + b = 0 then 0 else c (p + l + b - 1)))
  have he (k : ℕ) (hk : k ∈ range (B+1)) :
      pick b (fun y => pick p (fun x => x * (y * Moments.single k x y))) * c k =
        ∑ l ∈ range (B+2), f l k := by
    rw [Moments.pick_single,sum_mul]
    refine sum_subset (range_mono (by have := mem_range.mp hk; omega)) fun l _ hl => ?_
    have hh := mt mem_range.mpr hl
    rw [ite_eq_right (show k+1 ≠ p + l + b by omega),mul_zero,zero_mul]
  have hs (l : ℕ) : (∑ k ∈ range (B+1), f l k) = s l := by
    by_cases hp : p + l + b = 0
    · unfold f s
      simp [hp]
    rw [sum_eq_single (p + l + b - 1)]
    · unfold f s
      rw [ite_eq_left (by omega : p + l + b - 1+1 = p + l + b),ite_eq_right hp,mul_assoc]
    · intro k _ hk
      unfold f
      rw [ite_eq_right (show k+1 ≠ p + l + b by omega),mul_zero,zero_mul]
    intro hh
    have h := mt mem_range.mpr hh
    have ht := hz l (by omega)
    rw [ite_eq_right hp] at ht
    unfold f
    rw [ht,mul_zero]
  rw [sum_congr rfl he,sum_comm,sum_congr rfl (fun l _ => hs l)]
  symm
  refine sum_subset (range_mono (by omega)) fun l _ hl => ?_
  have h := mt mem_range.mpr hl
  rw [hz l (by omega),mul_zero,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting
