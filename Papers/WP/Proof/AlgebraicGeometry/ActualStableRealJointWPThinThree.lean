import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTwo
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedLowering

/-! Recover a cubic insertion using the zero mark, the dilaton, and the insertion equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

variable {P} {g : ℕ} {d : List ℕ}

theorem three_of (hg : 3 ≤ g) (h : Matches P g d) (hz : Matches P g (0 :: d))
    (hl : ∀ j : ℕ, j < d.length → Matches P g (d.set j (d[j]! - 1)))
    (hh : ∀ i : ℕ, 4 ≤ i → Matches P g (i :: d)) : Matches P g (3 :: d) := by
  intro m hm
  have hs : Stable g d.length := by unfold Stable; omega
  simp only [dimension,List.sum_cons,List.length_cons] at hm
  have h₀ := mixed_string P g d (m+3) hs
  have h₁ := mixed_dilaton P g d (m+2) hs
  have h₂ := mixed_step P g d (m+2)
  have hd := h (m+2) (by unfold dimension; omega)
  have hZ := hz (m+3) (by simp only [dimension,List.sum_cons,List.length_cons]; omega)
  have hj (j : ℕ) (hj : j ∈ Finset.range d.length) :
      (if d[j]! = 0 then (0 : ℝ) else mixedGap P g (d.set j (d[j]! - 1)) (m + 3)) = 0 := by
    split
    · rfl
    next h' =>
      have hj' := Finset.mem_range.mp hj
      have ht := mixed_lower_sum d ⟨j,hj'⟩ (by simpa [hj'] using h')
      apply hl j hj'
      simp only [dimension,List.length_set]
      simp [hj'] at ht ⊢
      omega
  have ht (i : Fin m) :
      mixedGap P g ((i.succ.succ.val + 2) :: d) (m + 2 - (i.succ.succ.val + 1)) = 0 := by
    apply hh
    · simp only [Fin.val_succ]; omega
    simp only [Fin.val_succ,dimension,List.sum_cons,List.length_cons]
    omega
  have hu (i : Fin m) :
      mixedGap P g ((i.succ.succ.succ.val + 1) :: d) (m + 3 - (i.succ.succ.succ.val + 1)) = 0 :=
    by
      apply hh
      · simp only [Fin.val_succ]; omega
      simp only [Fin.val_succ,dimension,List.sum_cons,List.length_cons]
      omega
  rw [hZ,Finset.sum_eq_zero hj,zero_add,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ] at h₀
  rw [hd,mul_zero,zero_add,Fin.sum_univ_succ,Fin.sum_univ_succ] at h₁
  rw [hd,mul_zero,Fin.sum_univ_succ,Fin.sum_univ_succ] at h₂
  simp only [hu,mul_zero,Finset.sum_const_zero,add_zero] at h₀
  simp only [ht,mul_zero,Finset.sum_const_zero,add_zero] at h₁ h₂
  norm_num [insertionCoeff,Nat.factorial,Nat.mod_eq_of_lt (show 2 < m+3 by omega)] at h₀ h₁ h₂
  linarith only [h₀,h₁,h₂]

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
