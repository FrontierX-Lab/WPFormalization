import Papers.WP.Proof.Combinatorics.RootedGenus.Physical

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

/-- Complete original labelled cusp sum on one actual genus allocation. All
component stability and inherited-root cusp constraints remain literal. -/
def rootCuspKernel (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (d a : Fin q → ℕ) (n : ℕ) (x : Fin r → ℝ) : ℝ :=
  ∑ sigma : Fin n → Fin q,
    if ((∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) ∧
      (∀ i∈U, cutCuspHistogram sigma i=d i)) then (S.cutData a sigma).volumeProduct G x else 0

/-- Fixed selected-root factors: same actual G volumes, original physical
slots, and the source dimension normalization. -/
def rootVolumeProduct (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ) (x : Fin r → ℝ) : ℝ :=
  ∏ i∈U, wpVolume G (h i) (S.degree i+d i)
    (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
      (2*Real.pi^2)^(dimension (h i) (S.degree i+d i))

/-- Original component Euler determines the exact allocation ratio; the
selected factors do not depend on the exterior genus vector. -/
theorem allocation_parent_ratio
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (g n : ℕ) (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hd : genusDeficit r q U h≤g) (hN : (∑ i∈U, d i)≤n)
    (b : Fin (Finset.univ\U).card → Fin (g+1))
    (hb : b∈genusAllocations (Finset.univ\U).card g (genusDeficit r q U h))
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    rootCuspKernel P G S U d (assemble U h (fun j => (b j).val)) n x/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(-(r : ℤ))/(∏ i∈U, ((d i).factorial : ℝ)))*
        rootVolumeProduct P G S U h d x*
      (PowerSeries.coeff (n-(∑ i∈U, d i))
        (∏ j, boundarySeries P G (b j).val (outsideDegrees S U j) (outsideLengths S U x j))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have ht := WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S
    (assemble U h (fun j => (b j).val)) d U g n hn hParent
    (assembled_root_stable S U h d _ hRoot) (assemble_euler S hS U h hd b hb) hN x hx
  rw [assembled_root_volume_product S U P G h d _ x,
    assembled_outside_series_product S U P G h _ x] at ht
  exact ht

end WP.V5.Stage1.RootedGenus
