import Papers.WP.Proof.Combinatorics.RootedGenus.Ratio

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedGenus
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
variable {r q : ℕ}

lemma assemble_fin_injective (U : Finset (Fin q)) (h : Fin q → ℕ) (g : ℕ) :
    Function.Injective (fun b : Fin (Finset.univ\U).card → Fin (g+1) => assemble U h (fun j => (b j).val)) := by
  intro b c he
  have hv := assemble_injective U h he
  funext j
  exact Fin.ext (congrFun hv j)

/-- Complete original connected genus and cusp allocation kernel. The family
is characterized by original Euler and fixed root genera, with no bound lost. -/
def jointKernel (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (x : Fin r → ℝ) : ℝ :=
  ∑ a∈completeGenusFamily r U h g, rootCuspKernel P G S U d a n x

lemma jointKernel_reindex (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hd : genusDeficit r q U h≤g) (x : Fin r → ℝ) :
    jointKernel P G S U h d g n x=
      ∑ b∈genusAllocations (Finset.univ\U).card g (genusDeficit r q U h),
        rootCuspKernel P G S U d (assemble U h (fun j => (b j).val)) n x := by
  rw [jointKernel,completeGenusFamily,ite_eq_left hd]
  exact Finset.sum_image (fun b _ c _ he => assemble_fin_injective U h g he)

/-- Sum the exact SAME-G volume ratios over every original outside genus
allocation. The right side is the existing literal boundaryGraphSeries. -/
theorem actual_joint_parent_ratio
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hN : (∑ i∈U, d i)≤n) (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    jointKernel P G S U h d g n x/cuspVolume G g n=
      if genusDeficit r q U h≤g then
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  by_cases hd : genusDeficit r q U h≤g
  · rw [ite_eq_left hd,jointKernel_reindex P G S U h d g n hd x,Finset.sum_div]
    calc
      _ = ∑ b∈genusAllocations (Finset.univ\U).card g (genusDeficit r q U h),
          ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
            rootVolumeProduct P G S U h d x*
          (PowerSeries.coeff (n-(∑ i∈U, d i))
            (∏ j, boundarySeries P G (b j).val (outsideDegrees S U j) (outsideLengths S U x j))/
              realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact allocation_parent_ratio P G S hS U h d g n hn hParent hRoot hd hN b hb x hx
      _ = _ := by
        simp only [boundaryGraphSeries,map_sum,Finset.mul_sum,Finset.sum_div]
  · simp only [ite_eq_right hd,jointKernel,completeGenusFamily,Finset.sum_empty,zero_div]

end WP.V5.Stage1.RootedGenus
