import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveDegree

/-! The primitive boundary formula determines all geometric descendants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Analysis.DifferentialPolynomials

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Descendant

variable (P : WP.PsiTheory)
theorem fixed_genus (H : PrimitiveBoundary) (D : Dilaton) (g : ℕ) (L : Lower P g) :
    ∀ d, geometricPsi g d = P.psi g d := by
  suffices ∀ n, ∀ d : List ℤ, d.length = n → geometricPsi g d = P.psi g d by
    exact fun d => this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let N := 3 * (g : ℤ) - 3 + n
    have h : ∀ k : ℕ, ∀ m : ℤ, ∀ d : List ℤ, (m :: d).length = n → N - m < k →
        geometricPsi g (m :: d) = P.psi g (m :: d) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k hk =>
        intro m d hn hm
        refine reduce P D g (m :: d) (fun e he => ih _ (by omega) e rfl) ?_
        intro hp hd hg
        have h₀ := hp m List.mem_cons_self
        have hsum := List.sum_nonneg (l := d) fun i hi =>
          le_trans (by decide : (0 : ℤ) ≤ 2) (hp i (by simp [hi]))
        have hk₀ : 0 < k := by
          simp only [List.sum_cons,hn] at hd
          unfold N at hm
          omega
        by_cases hbig : ∃ i ∈ d, m < i
        · obtain ⟨i,hi,hi'⟩ := hbig
          have he := List.perm_cons_erase (show i ∈ m :: d by simp [hi])
          apply use_permutation P he
          exact hk (k - 1) (by omega) i _ (he.length_eq.symm.trans hn) (by omega)
        apply head_of_boundary P H g hg L m d h₀ _ hd
        · intro e he
          exact hk (k - 1) (by omega) _ e (by simp [he,← hn]) (by omega)
        intro i hi
        exact ⟨hp i (by simp [hi]),le_of_not_gt fun h' => hbig ⟨i,hi,h'⟩⟩
    rintro (_|⟨m,d⟩) hn
    · refine reduce P D g [] (fun e he => False.elim (by simp at he)) ?_
      intro _ hd hg
      simp at hd
      omega
    exact h ((N - m).toNat + 1) m d hn (by omega)

theorem compare (H : PrimitiveBoundary) (D : Dilaton) : geometricPsi = P.psi := by
  funext g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    exact funext (fixed_genus P H D g fun j hj d => congrFun (ih j hj) d)

theorem sorted (H : PrimitiveBoundary) (D : Dilaton) : SortedDVV := by
  intro g m d hg hm hp _ _
  rw [compare topologicalPsiTheory H D]
  apply topologicalPsiTheory.dvv
  · intro i hi
    have := (List.pairwise_cons.mp hp).1 i hi
    omega
  unfold WP.complexity
  omega

end Descendant

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
