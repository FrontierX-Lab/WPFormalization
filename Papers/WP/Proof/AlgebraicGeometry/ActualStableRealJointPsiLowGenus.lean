import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiFields
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalDilaton

/-! String and dilaton determine every signed genus-zero and genus-one integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Analysis.DifferentialPolynomials

theorem geometricPsi_string_at (g : ℕ) {e d : List ℤ} (he : e.Perm (0 :: d))
    (hs : WP.Stable g d.length) :
    geometricPsi g e = ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) :=
  (geometricPsi_symmetry g _ _ he).trans (geometricPsi_string g d hs)

theorem geometricPsi_dilaton_at (g : ℕ) {e d : List ℤ} (he : e.Perm (1 :: d))
    (hs : WP.Stable g d.length) :
    geometricPsi g e = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d :=
  (geometricPsi_symmetry g _ _ he).trans (geometricPsi_dilaton g d hs)

theorem geometricPsi_low_genus {g : ℕ} (hg : g ≤ 1) (d : List ℤ) :
    geometricPsi g d = tauPsi g d := by
  suffices ∀ n : ℕ, ∀ e : List ℤ, e.length = n →
      geometricPsi g e = topologicalPsiTheory.psi g e from this _ d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e he
    apply Descendant.reduce topologicalPsiTheory geometricPsi_dilaton g e
    · intro f hf
      exact ih _ (hf.trans_eq he) f rfl
    intro _ _ h
    omega

theorem actual_pure_low_genus {g n : ℕ} (hg : g ≤ 1) (hs : WP.Stable g n)
    (d : Fin n → ℕ) (ht : ∑ j, d j = WP.dimension g n) :
    actualIntegral hs (@markedProduct n (Carrier hs) (ring hs) (marked hs) d) =
      WP.pure topologicalPsiTheory g (List.ofFn d) :=
  (geometricPsi_reindexed_top hs d ht (List.Perm.refl _)).symm.trans
    (geometricPsi_low_genus hg _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
