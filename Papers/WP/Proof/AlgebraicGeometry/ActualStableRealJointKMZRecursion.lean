import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZBackground

/-! A fixed mixed coefficient needs only finitely many forgetful tests in the same genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Collision (stable_succ)

namespace KMZ

theorem normalized_eq (g m : ℕ) (d : List ℕ) (hs : WP.Stable g d.length)
    (hd : d.sum + m = WP.dimension g d.length)
    (h : ∀ n, d.length ≤ n → n < d.length + m → GermForgetful g n) :
    normalized d hs m = backgroundSum g d m := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      have el : List.ofFn (fun i : Fin d.length => d[i]) = d := List.ofFn_getElem
      have ht := actualPureIdentification g _ (fun i : Fin d.length => d[i]) hs
        (by rw [← List.sum_ofFn, el]; omega)
      rw [el] at ht
      rw [normalized, actual_pure, ht]
      simp [backgroundSum, backgrounds_zero, backgroundDegrees, pureValue]
    have hp := Nat.pos_of_ne_zero hm
    apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm)
    rw [step d hs (h _ le_rfl (by omega)) m hp, backgroundSum_step]
    apply Finset.sum_congr rfl
    intro i _
    refine congrArg (fun x => ((i.val + 1 : ℕ) : ℝ) *
      WP.External.TopPairing.insertionCoeff i.val * x) ?_
    apply ih (m - (i.val + 1)) (by omega)
    · simp only [List.sum_cons, List.length_cons]
      unfold WP.Stable at hs
      unfold WP.dimension at hd ⊢
      omega
    intro n hn hnm
    simp only [List.length_cons] at hn hnm
    exact h n (by omega) (by omega)

theorem transform (g n : ℕ) (d : Fin n → ℕ) (hs : WP.Stable g n)
    (hd : ∑ i, d i ≤ WP.dimension g n)
    (h : ∀ r, n ≤ r → r < n + (WP.dimension g n - ∑ i, d i) → GermForgetful g r) :
    actualMixed hs (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) := by
  suffices ∀ L : List ℕ, List.ofFn d = L →
      actualMixed hs (WP.dimension g n - ∑ i, d i) d /
        (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g L from this _ rfl
  intro L hL
  have hn : n = L.length := by
    simpa only [List.length_ofFn] using congrArg List.length hL
  subst n
  have he : d = fun i : Fin L.length => L[i] := by
    apply List.ofFn_injective
    rw [hL]
    exact List.ofFn_getElem.symm
  have es : ∑ i, d i = L.sum := by rw [← List.sum_ofFn, hL]
  rw [es] at hd h ⊢
  rw [he]
  exact normalized_eq g _ L hs (Nat.add_sub_of_le hd) h

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
