import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPsiFields

/-! Pure identification on every stable fibre and its contribution to the mixed identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

theorem actualPureIdentification (g n : ℕ) (d : Fin n → ℕ) (hs : WP.Stable g n)
    (ht : ∑ i, d i = WP.dimension g n) :
    actualIntegral hs (@markedProduct n (Carrier hs) (ring hs) (marked hs) d) =
      geometricPsi g ((List.ofFn d).map Int.ofNat) :=
  (geometricPsi_reindexed_top hs d ht (List.Perm.refl _)).symm

/-- The original background sum evaluated on the actual signed Chern numbers. -/
def geometricKappaSum (g : ℕ) (d : List ℕ) : ℝ :=
  ∑ l ∈ WP.backgrounds (WP.deficit g d),
    geometricPsi g ((d ++ WP.backgroundDegrees l).map Int.ofNat) *
      ∏ i : Fin (WP.deficit g d),
        (((-1 : ℝ) ^ (i.val + 2) / (i.val + 1).factorial) ^ (l i)) / (l i).factorial

theorem actualKappaSum_top (g n : ℕ) (d : Fin n → ℕ) (hs : WP.Stable g n)
    (ht : ∑ i, d i = WP.dimension g n) :
    actualMixed hs (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) := by
  have hz : WP.deficit g (List.ofFn d) = 0 := by
    rw [WP.deficit, List.length_ofFn, List.sum_ofFn, ht]
    simp
  have hsum : geometricKappaSum g (List.ofFn d) =
      geometricPsi g ((List.ofFn d).map Int.ofNat) := by
    unfold geometricKappaSum
    generalize WP.deficit g (List.ofFn d) = m at hz ⊢
    subst m
    simp [WP.backgrounds_zero, WP.backgroundDegrees]
  rw [hsum, ht, Nat.sub_self, actual_pure, actualPureIdentification g n d hs ht]
  simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
