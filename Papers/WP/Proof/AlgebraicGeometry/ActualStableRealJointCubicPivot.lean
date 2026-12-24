import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBridge

/-! Compare the original right-hand side with at most one other marking. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External.TopPairing (insertionCoeff)

open Cutting

variable (P : PsiTheory)

private theorem unstable (d : List ℤ) (hd : d.length ≤ 1) (I : Finset ℕ) (u : ℤ) :
    weighted P.psi 0 (u :: WP.selected d I) = 0 := by
  have he := (WP.selected_partition_perm d I).length_eq
  rw [List.length_append] at he
  rw [weighted, P.vanish, mul_zero]
  left
  unfold Stable
  rw [List.length_cons]
  omega

theorem rhs_short (h7 : geometricPsi 3 [7] = P.psi 3 [7]) (pivot : ℕ) (d : List ℤ)
    (hd : d.length ≤ 1) : dvvRHS geometricPsi 3 pivot d = dvvRHS P.psi 3 pivot d := by
  have hw {g : ℕ} (hg : g ≤ 2) (e : List ℤ) :
      weighted geometricPsi g e = weighted P.psi g e :=
    congrArg (doubleWeight e * ·) (congrFun (psi_through_two P hg) e)
  have he (z : ℤ) : weighted geometricPsi 3 [z] = weighted P.psi 3 [z] := by
    rw [weighted,weighted]
    by_cases hz : z = 7
    · rw [hz,h7]
    have hn : ([z] : List ℤ).sum ≠ 3 * (3 : ℤ) - 3 + ([z] : List ℤ).length := by
      simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      omega
    rw [geometricPsi_vanish 3 _ (.inr (.inr hn)),P.vanish 3 _ (.inr (.inr hn))]
  rw [dvvRHS,dvvRHS]
  simp only [hw (show 3 - 1 ≤ 2 by decide)]
  apply congrArg₂ (· + ·)
  · apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro j hj
    have hu := Finset.mem_range.mp hj
    have ht : d.eraseIdx j = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_eraseIdx_of_lt hu]
      omega
    rw [ht,he]
  apply congrArg ((1/2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro I _
  have hu := Finset.mem_range.mp hj
  rcases (show j = 0 ∨ j = 3 ∨ (j ≤ 2 ∧ 3 - j ≤ 2) by omega) with rfl|rfl|⟨a,b⟩
  · rw [hw (show 0 ≤ 2 by decide),unstable P d hd,zero_mul,zero_mul]
  · rw [Nat.sub_self,hw (show 0 ≤ 2 by decide),unstable P d hd,mul_zero,mul_zero]
  rw [hw a,hw b]

theorem short_iff (h7 : geometricPsi 3 [7] = P.psi 3 [7]) (pivot : ℕ) (d : List ℤ)
    (hd : d.length ≤ 1) (hn : ∀ i ∈ d, 0 ≤ i) :
    weighted geometricPsi 3 ((pivot : ℤ) :: d) = dvvRHS geometricPsi 3 pivot d ↔
      geometricPsi 3 ((pivot : ℤ) :: d) = P.psi 3 ((pivot : ℤ) :: d) := by
  rw [rhs_short P h7 pivot d hd, ← P.dvv 3 pivot d hn (by unfold complexity; omega),
    weighted, weighted]
  exact mul_right_inj' (doubleWeight_pos _).ne'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
