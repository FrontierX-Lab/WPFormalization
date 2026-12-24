import Papers.WP.Proof.Combinatorics.RootedTransfer.Kernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedTransfer
open Set WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedOrbit WP.V5.Stage1.BoundaryGraph

/-- Actual original fixed-skeleton orbit volume sums satisfy the source
positive-coefficient estimate with one C,M chosen BEFORE h,d,g,n,F and the
whole physical box. No decorated MI or statistical conclusion is a field. -/
theorem actual_orbit_coefficient_transfer
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (L0 : ℝ) (hL0 : 0≤L0) :
    ∃ C M : ℝ, 0<C ∧ 0<M ∧ ∀ (h d : Fin q → ℕ) (g n : ℕ)
      (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n))) (x : Fin r → ℝ),
      (∀ e, x e∈Icc (0 : ℝ) L0) →
      (∀ o∈F, ∀ i∈U, (CutGraphOrbits.allocation T S o).1 i=h i) →
      (∀ o∈F, ∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i) →
      (∀ i∈U, Stable (h i) (S.degree i+d i)) →
      2*genusDeficit r q U h+(Finset.univ\U).card+16≤g →
      (∑ i∈U, d i)≤n → M ≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      let xs := primitiveSaddleX g n
      xs∈Ioo (0 : ℝ) xCritical ∧
      (∑ o∈F, (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
        ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
          rootVolumeProduct P G S U h d x*
        (C*xs^((((∑ i∈U, d i) : ℕ) : ℤ)-1)*
          (boundaryGraphValue P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h) xs/
            markedF P g 1 xs)) := by
  obtain ⟨C,M,hC,hM,ht⟩ := actual_joint_kernel_transfer P G S hS U hU L0 hL0
  refine ⟨C,M,hC,hM,?_⟩
  intro h d g n F x hx hRoots hCusps hRoot hg hN hsize
  have hb := ht h d g n x hx hRoot hg hN hsize
  refine ⟨hb.1,?_⟩
  exact (div_le_div_of_nonneg_right
    (actual_orbit_sum_le_joint P G H T S hS F U h d hRoots hCusps x (fun e => (hx e).1))
    (show 0≤cuspVolume G g n from ENNReal.toReal_nonneg)).trans hb.2

end WP.V5.Stage1.RootedTransfer
