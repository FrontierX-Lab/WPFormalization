import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefTopBoundary

/-! Evaluate the first two logarithmic insertions directly on the given intersection realization. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem backgrounds_two : backgrounds 2 = {![2, 0], ![0, 1]} := by
  ext l
  constructor
  · intro hl
    have hs := (Finset.mem_filter.mp hl).2
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hs
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.eq_zero_or_pos (l 1) with h | h
    · left
      funext i
      fin_cases i <;> norm_num <;> omega
    · right
      funext i
      fin_cases i <;> norm_num <;> omega
  · intro hl
    rw [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(![2, 0] : Fin 2 → Fin 3), Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i
        fin_cases i <;> rfl
      · norm_num [Fin.sum_univ_two]
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(![0, 1] : Fin 2 → Fin 3), Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i
        fin_cases i <;> rfl
      · norm_num [Fin.sum_univ_two]

variable {P} (R : IntersectionRealization P) (g : ℕ)
local notation "κ" => DMClasses.kappa₁ (R.classes g 1)
local notation "ψ" => DMClasses.psi (R.classes g 1) 0

theorem psi_top (hg : 2 ≤ g) :
    (R.classes g 1).integral (ψ ^ (3 * g - 2)) =
      P.psi g [((3 * g - 2 : ℕ) : ℤ)] := by
  have h := R.pure_identification g 1 (fun _ => 3 * g - 2) (by unfold Stable; omega)
    (by rw [Fin.sum_univ_one]; unfold dimension; omega)
  simpa [pure, List.ofFn_const] using h

theorem with_one (hg : 2 ≤ g) :
    (R.classes g 1).integral (κ * ψ ^ (3 * g - 3)) =
      P.psi g [2, ((3 * g - 3 : ℕ) : ℤ)] := by
  have h := R.kappa_psi_transform g 1 (fun _ => 3 * g - 3) (by unfold Stable; omega)
    (by rw [Fin.sum_univ_one]; unfold dimension; omega)
  rw [Fin.sum_univ_one, List.ofFn_const] at h
  have he : dimension g 1 - (3 * g - 3) = 1 := by unfold dimension; omega
  have hm : deficit g [3 * g - 3] = 1 := by
    simp only [deficit, List.length_singleton, List.sum_singleton, he]
  rw [List.replicate_succ, List.replicate_zero, he, kappaPsiSum, hm] at h
  norm_num [mixedIntegral, backgrounds_one, backgroundDegrees,
    Fin.prod_univ_one, pure, List.finRange_succ] at h
  exact h.trans (P.symmetry g _ _ (List.Perm.swap _ _ []))

theorem with_two (hg : 2 ≤ g) :
    (R.classes g 1).integral (κ ^ 2 * ψ ^ (3 * g - 4)) =
      P.psi g [2, 2, ((3 * g - 4 : ℕ) : ℤ)] - P.psi g [3, ((3 * g - 4 : ℕ) : ℤ)] := by
  have h := R.kappa_psi_transform g 1 (fun _ => 3 * g - 4) (by unfold Stable; omega)
    (by rw [Fin.sum_univ_one]; unfold dimension; omega)
  rw [Fin.sum_univ_one, List.ofFn_const] at h
  have he : dimension g 1 - (3 * g - 4) = 2 := by unfold dimension; omega
  have ht : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
    intro hh
    have hu := congrFun hh 0
    norm_num at hu
  have hm : deficit g [3 * g - 4] = 2 := by
    simp only [deficit, List.length_singleton, List.sum_singleton, he]
  rw [List.replicate_succ, List.replicate_zero, he, kappaPsiSum, hm] at h
  norm_num [mixedIntegral, backgrounds_two, backgroundDegrees, ht,
    Fin.prod_univ_two, pure, List.finRange_succ, Nat.factorial] at h
  have h₁ := P.symmetry g _ _
    (List.Perm.swap (3 : ℤ) ((3 * g - 4 : ℕ) : ℤ) [])
  have h₂ := P.symmetry g _ _
    ((List.Perm.swap (2 : ℤ) ((3 * g - 4 : ℕ) : ℤ) [2]).trans
      ((List.Perm.swap (2 : ℤ) ((3 * g - 4 : ℕ) : ℤ) []).cons 2))
  rw [h₁, h₂] at h
  linarith only [h]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
