import Papers.WP.Proof.Combinatorics.RootedProfile.Families

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedProfile
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SkeletonSeries
variable {r q : ℕ}

/-- Literal complete original genus/cusp kernel for the fixed finite exterior
profile. It is summed over actual original full genus vectors, not defined
by the desired coefficient ratio. -/
def profileKernel (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (A : Finset (Fin (Finset.univ\U).card → ℕ)) (x : Fin r → ℝ) : ℝ :=
  ∑ a∈profileGenusFamily r U h g A, rootCuspKernel P G S U d a n x

lemma profileKernel_reindex (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (A : Finset (Fin (Finset.univ\U).card → ℕ))
    (hd : genusDeficit r q U h≤g) (x : Fin r → ℝ) :
    profileKernel P G S U h d g n A x=∑ a∈A, rootCuspKernel P G S U d (assemble U h a) n x := by
  rw [profileKernel,profileGenusFamily,ite_eq_left hd]
  exact Finset.sum_image (fun a _ b _ he => assemble_injective U h he)

/-- Exact SAME-G coefficient ratio for every original finite genus-profile
family. Every root and cusp label retains the previous literal normalization;
no numerical function/estimate or profile cardinality is assumed. -/
theorem profile_parent_ratio
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (A : Finset (Fin (Finset.univ\U).card → ℕ))
    (hA : ∀ a∈A, (∑ j, a j)=g-genusDeficit r q U h) (hN : (∑ i∈U, d i)≤n)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    profileKernel P G S U h d g n A x/cuspVolume G g n=
      if genusDeficit r q U h≤g then
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (allocatedBoundarySeries P G (outsideDegrees S U) (outsideLengths S U x) A)/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  by_cases hd : genusDeficit r q U h≤g
  · rw [ite_eq_left hd,profileKernel_reindex P G S U h d g n A hd x,Finset.sum_div]
    calc
      _ = ∑ a∈A,
          ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
            rootVolumeProduct P G S U h d x*
          (PowerSeries.coeff (n-(∑ i∈U, d i))
            (∏ j, boundarySeries P G (a j) (outsideDegrees S U j) (outsideLengths S U x j))/
              realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ht := WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S
          (assemble U h a) d U g n hn hParent
          (assembled_root_stable S U h d a hRoot)
          (assemble_euler_natural S hS U h hd a (hA a ha)) hN x hx
        rw [assembled_root_volume_product S U P G h d a x,
          assembled_outside_series_product S U P G h a x] at ht
        exact ht
      _ = _ := by
        simp only [allocatedBoundarySeries,map_sum,Finset.mul_sum,Finset.sum_div]
  · simp only [ite_eq_right hd,profileKernel,profileGenusFamily,Finset.sum_empty,zero_div]

end WP.V5.Stage1.RootedProfile
