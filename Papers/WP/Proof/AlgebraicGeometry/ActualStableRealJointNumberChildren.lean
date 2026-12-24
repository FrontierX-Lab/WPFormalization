import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberLifted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCoeffLaw

/-! Scale all signed numerical rows at zero in the physical divided-power units. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

open WP.PositiveConvolution

theorem coeff_scaled (g : ℕ) (d : List ℕ) :
    coeff g d.get = 4 ^ WP.deficit g d * WP.normalized standard g d 0 := by
  have he : ∑ i, d.get i = d.sum := by rw [← List.sum_ofFn,List.ofFn_get]
  rw [coeff,he,List.ofFn_get]
  by_cases hs : WP.Stable g d.length
  · by_cases hd : d.sum ≤ WP.dimension g d.length
    · rw [ite_eq_left ⟨hs,hd⟩,WP.mixedBracket_eq_scaled_normalized_zero]
      rw [div_eq_iff (by positivity),mul_right_comm,← pow_add,WP.deficit,Nat.sub_add_cancel hd]
    rw [WP.normalized_excess _ _ _ _ (lt_of_not_ge hd)]
    simp [hd]
  rw [WP.normalized_unstable _ _ _ _ hs]
  simp [hs]

def entry (g : ℕ) (d : List ℤ) : ℝ :=
  if ∀ k ∈ d, 0 ≤ k then coeff g (d.map Int.toNat).get else 0

theorem entry_nat (g : ℕ) (d : List ℕ) : entry g (d.map Int.ofNat) = coeff g d.get := by
  have he : (d.map Int.ofNat).map Int.toNat = d := by simp [Function.comp_def]
  rw [entry,ite_eq_left (by simp),he]

def coeffChildren (g p : ℕ) (d : List ℤ) : ℝ :=
  (∑ j ∈ Finset.range d.length, (2 * (d[j]! : ℝ) + 1) *
    entry g (((p : ℤ) + d[j]! - 1) :: d.eraseIdx j)) +
  (if g = 0 then 0 else (1/2 : ℝ) * ∑ u ∈ Finset.range (p - 1),
    entry (g - 1) ((u : ℤ) :: ((p : ℤ) - 2 - u) :: d)) +
  (1/2 : ℝ) * ∑ u ∈ Finset.range (p - 1), ∑ k ∈ Finset.range (g + 1),
    ∑ I ∈ (Finset.range d.length).powerset,
      entry k ((u : ℤ) :: WP.selected d I) *
      entry (g - k) (((p : ℤ) - 2 - u) :: WP.selected d ((Finset.range d.length) \ I))

theorem signed_scale (k : ℕ) (d : List ℤ) :
    entry k d = (4 : ℝ) ^ signedDeficit k d * WP.piSigned standard k d 0 := by
  unfold entry WP.piSigned
  split
  next he =>
    rw [coeff_scaled]
    let e := d.map Int.toNat
    by_cases hs : WP.Stable k e.length
    · by_cases hd : e.sum ≤ WP.dimension k e.length
      · have hh := signedDeficit_map_nat k e hs hd
        rw [show e.map Int.ofNat = d from WP.map_ofNat_toNat d he] at hh
        rw [hh,zpow_natCast]
      rw [WP.normalized_excess _ _ _ _ (lt_of_not_ge hd),mul_zero,mul_zero]
    rw [WP.normalized_unstable _ _ _ _ hs,mul_zero,mul_zero]
  exact (mul_zero _).symm

theorem children_scale (g p : ℕ) (d : List ℤ) :
    coeffChildren g p d =
      (4 : ℝ) ^ signedDeficit g ((p : ℤ) :: d) * WP.normalizedChildren standard g p d 0 := by
  let z := (4 : ℝ) ^ signedDeficit g ((p : ℤ) :: d)
  rw [coeffChildren,WP.normalizedChildren,mul_add z,mul_add z]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [signed_scale,merged_deficit g p d j (Finset.mem_range.mp hj),mul_left_comm]
    rfl
  · by_cases hg : g = 0
    · simp [hg]
    rw [ite_eq_right hg,ite_eq_right hg,mul_left_comm z]
    apply congrArg (fun t : ℝ => 1 / 2 * t)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [signed_scale,handle_deficit g p d u hg]
    rfl
  rw [mul_left_comm z]
  apply congrArg (fun t : ℝ => 1 / 2 * t)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun I _ => ?_
  have hkg := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [signed_scale,signed_scale,mul_mul_mul_comm,
    ← zpow_add₀ (show (4 : ℝ) ≠ 0 by norm_num),split_deficit g p d u k I hkg]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
