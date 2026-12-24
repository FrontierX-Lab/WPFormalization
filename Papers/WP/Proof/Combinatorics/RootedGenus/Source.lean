import Papers.WP.Proof.Combinatorics.RootedGenus.GenusSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedGenus
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.CarrierCut
variable {r q : ℕ}

/-- Impossible inherited-cusp counts contribute zero, with no stability,
geometry or nonnegative-length assumptions needed for the combinatorial fact. -/
lemma rootCuspKernel_overflow (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (d a : Fin q → ℕ) (n : ℕ)
    (hN : ¬(∑ i∈U, d i)≤n) (x : Fin r → ℝ) : rootCuspKernel P G S U d a n x=0 := by
  apply Finset.sum_eq_zero
  intro sigma _
  have hr : ¬∀ i∈U, cutCuspHistogram sigma i=d i := by
    intro he
    have hsum : (∑ i∈U, d i)=∑ i∈U, cutCuspHistogram sigma i :=
      (Finset.sum_congr rfl he).symm
    have hle : (∑ i∈U, cutCuspHistogram sigma i)≤∑ i, cutCuspHistogram sigma i :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have ht := cutCuspHistogram_sum sigma
    exact hN (by omega)
  exact ite_eq_right (fun hh => hr hh.2)

lemma jointKernel_overflow (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (g n : ℕ)
    (hN : ¬(∑ i∈U, d i)≤n) (x : Fin r → ℝ) : jointKernel P G S U h d g n x=0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact rootCuspKernel_overflow P G S U d a n hN x

/-- Full original finite genus/cusp identity with BOTH impossible prefixes
explicitly zero. This includes every original labelled cusp allocation and
all natural genus allocations with original root genera and Euler. -/
theorem actual_joint_parent_ratio_all_prefixes
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    jointKernel P G S U h d g n x/cuspVolume G g n=
      if genusDeficit r q U h≤g ∧ (∑ i∈U, d i)≤n then
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  by_cases hN : (∑ i∈U, d i)≤n
  · rw [actual_joint_parent_ratio P G S hS U h d g n hn hParent hRoot hN x hx]
    simp only [hN,and_true]
  · rw [jointKernel_overflow P G S U h d g n hN x,zero_div,ite_eq_right (fun ht => hN ht.2)]

/-- Source prefactor literally n P^(sigma-k)/product a0!, now with the
complete exterior genus sum. Cross-root seams remain original actual edges;
no carrier exchange, slot factorial or integration identity is asserted. -/
theorem actual_joint_source_prefactor
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    jointKernel P G S U h d g n x/cuspVolume G g n=
      if genusDeficit r q U h≤g ∧ (∑ i∈U, d i)≤n then
        ((n : ℝ)*(2*Real.pi^2)^(((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))/
          (∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  rw [WP.V5.Stage1.RootedSkeleton.negative_edge_exponent S U hCover]
  exact actual_joint_parent_ratio_all_prefixes P G S hS U h d g n hn hParent hRoot x hx

end WP.V5.Stage1.RootedGenus
