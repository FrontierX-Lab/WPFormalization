import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberUnsigned

/-! Numerical coefficients satisfy the unsigned law for every genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

open WP.PositiveConvolution

theorem scaled_convolution (g p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (WP.deficit g (p :: d) + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) := by
  have hs : WP.Stable g (d.length + 1) := by unfold WP.complexity at hh; unfold WP.Stable; omega
  rw [coeff_scaled,WP.normalized_positive_convolution standard g p d 0 hh hd
    ⟨le_rfl,WP.y₀_pos.le⟩,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have he := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [children_scale,raised_deficit p l d hs hd,← Nat.cast_sub he,zpow_natCast,
    kernelWeight,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le he]

theorem extended_convolution (g p : ℕ) (d : List ℕ)
    (hh : 2 ≤ WP.complexity g (d.length + 1))
    (m : ℕ) (hm : WP.deficit g (p :: d) ≤ m) :
    coeff g (p :: d).get = ∑ l ∈ Finset.range (m + 1),
      kernelWeight l * coeffChildren g (p + l) (d.map Int.ofNat) := by
  by_cases hd : (p :: d).sum ≤ WP.dimension g (d.length + 1)
  · rw [scaled_convolution g p d hh hd]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun l _ hl => ?_
    have hlt := mt Finset.mem_range.mpr hl
    rw [WP.deficit,List.length_cons] at hlt
    rw [raised_excess _ _ _ _ (by omega),mul_zero]
  have he : coeff g (p :: d).get = 0 := by
    unfold coeff
    apply ite_eq_right
    rintro ⟨_,e⟩
    rw [← List.sum_ofFn,List.ofFn_get] at e
    exact hd e
  rw [he]
  refine (Finset.sum_eq_zero fun l _ => ?_).symm
  rw [raised_excess _ _ _ _ (by omega),mul_zero]

def CoeffLaw (g : ℕ) : Prop :=
  ∀ (p : ℕ) (d : List ℕ), 2 ≤ WP.complexity g (d.length + 1) →
    ∀ m, WP.deficit g (p :: d) ≤ m →
      coeff g (p :: d).get = ∑ l ∈ Finset.range (m + 1),
        kernelWeight l * natChildren g (p + l) d

theorem all_coeff (g : ℕ) : CoeffLaw g := by
  intro p d hh m hm
  rw [extended_convolution g p d hh m hm]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (unsigned g (p + l) d)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
