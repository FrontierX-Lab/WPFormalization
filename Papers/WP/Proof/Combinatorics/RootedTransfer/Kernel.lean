import Papers.WP.Proof.Combinatorics.RootedTransfer.Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedTransfer
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph

lemma rootVolumeProduct_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (x : Fin r → ℝ) :
    0≤rootVolumeProduct P G S U h d x := by
  apply Finset.prod_nonneg
  intro i _
  exact div_nonneg ENNReal.toReal_nonneg (pow_nonneg (by positivity) _)

lemma sourcePrefactor_nonneg {q : ℕ} (U : Finset (Fin q)) (d : Fin q → ℕ) (n r : ℕ) :
    0≤(n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)) := by
  apply div_nonneg
  · exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by positivity) _)
  · positivity

/-- Source positive-convolution coefficient comparison applied to the SAME
complete actual genus/cusp WP kernel, with exact selected-root volumes and
factorials. Constants precede every h,d,g,n and the whole physical box. -/
theorem actual_joint_kernel_transfer
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (h d : Fin q → ℕ) (g n : ℕ) (x : Fin r → ℝ),
      (∀ e, x e∈Icc (0 : ℝ) L0) → (∀ i∈U, Stable (h i) (S.degree i+d i)) →
      2*genusDeficit r q U h+(Finset.univ\U).card+16≤g →
      (∑ i∈U, d i)≤n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
      jointKernel P G S U h d g n x/cuspVolume G g n≤
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (C*xs^((((∑ i∈U, d i) : ℕ) : ℤ)-1)*
          (boundaryGraphValue P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h) xs/
            markedF P g 1 xs)) := by
  obtain ⟨C,M,hC,hM,ht⟩ := actual_joint_coefficient_transfer P G S hS U hU L0 hL0
  refine ⟨C,M,hC,hM,?_⟩
  intro h d g n x hx hRoot hg hN hsize
  have hb := ht h d g n x hx hg hN hsize
  have hn0 : 0<((n-1 : ℕ) : ℝ) := hM.trans_le (hsize.trans (min_le_right _ _))
  have hn1 : 0<n-1 := by exact_mod_cast hn0
  have hn : 1≤n := by omega
  have hParent : Stable g n := by unfold Stable;omega
  have hd : genusDeficit r q U h≤g := by omega
  refine ⟨hb.1,?_⟩
  rw [actual_joint_parent_ratio P G S hS U h d g n hn hParent hRoot hN x (fun e => (hx e).1),ite_eq_left hd]
  exact mul_le_mul_of_nonneg_left hb.2
    (mul_nonneg (sourcePrefactor_nonneg U d n r) (rootVolumeProduct_nonneg P G S U h d x))

end WP.V5.Stage1.RootedTransfer
