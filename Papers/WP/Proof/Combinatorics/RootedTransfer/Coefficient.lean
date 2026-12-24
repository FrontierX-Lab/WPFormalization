import Papers.WP.Proof.Combinatorics.RootedTransfer.Physical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedTransfer
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph

/-- Actual full exterior-genus boundaryGraphSeries at the ORIGINAL parent
saddle satisfies the source coefficient inequality uniformly over the full
physical length box. One C,M is chosen before all root genera/cusps and g,n;
no saddle compactness or approach-rate restriction is introduced. -/
theorem actual_joint_coefficient_transfer
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (h d : Fin q → ℕ) (g n : ℕ) (x : Fin r → ℝ),
      (∀ e, x e∈Icc (0 : ℝ) L0) →
      2*genusDeficit r q U h+(Finset.univ\U).card+16≤g →
      (∑ i∈U, d i)≤n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
        PowerSeries.coeff (n-(∑ i∈U, d i))
          (boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)≤
          C*xs^((((∑ i∈U, d i) : ℕ) : ℤ)-1)*
            (boundaryGraphValue P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h) xs/
              markedF P g 1 xs) := by
  obtain ⟨C,M,hC,hM,ht⟩ := literal_parent_boundary_transfer P G (Finset.univ\U).card
    (outsideDegrees S U) (outsideDegrees_positive S hS U hU) L0 hL0
  refine ⟨C,M,hC,hM,?_⟩
  intro h d g n x hx hg hN hsize
  have hb := ht g (genusDeficit r q U h) (∑ i∈U, d i) n (outsideLengths S U x)
    (naturalGenusFamily (Finset.univ\U).card g (genusDeficit r q U h))
    (outsideLengths_box S U x L0 hx) (naturalGenusFamily_sum _ _ _) hg hN hsize
  simpa only [naturalGenusFamily_series,naturalGenusFamily_value] using hb

end WP.V5.Stage1.RootedTransfer
