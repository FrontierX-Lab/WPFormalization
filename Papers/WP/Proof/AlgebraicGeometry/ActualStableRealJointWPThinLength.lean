import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinCost

/-! Reconstruct every mixed coefficient inductively. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

variable {P} {g : ℕ}

theorem sparse_all (hg : 3 ≤ g) (H : Samples P g) :
    ∀ d : List ℕ, 0 < d.length → Matches P g d := by
  suffices ∀ n : ℕ, 0 < n →
      ∀ d : List ℕ, d.length = n → Matches P g d from fun d hn => this _ hn d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    suffices ∀ b : ℕ, ∀ d : List ℕ, d.length = n → weight d = b → Matches P g d from
      fun d hd => this _ d hd rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b wh =>
      intro d hd hb
      by_cases he : d.length = 1
      · exact from_sample hg H (by omega) (.inl he) (.inl he)
      exact lower_cost hg H (by omega)
        (fun e h => ih e.length (by omega) (by omega) e rfl)
        (fun e h h' => wh (weight e) (by omega) e (h.trans hd) rfl)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
