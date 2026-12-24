import Papers.WP.Proof.Combinatorics.RootedSkeleton.ParentRatio
import Papers.WP.Proof.Combinatorics.CarrierCut.Edges

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v
namespace WP.V5.Stage1.RootedSkeleton
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.CarrierCut

lemma negative_edge_exponent {r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0) ∈ U ∨ S.edgeVertex (e,1) ∈ U) :
    (((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))=-(r : ℤ) := by
  have h := carrierSlots_eq_edges_add_internal S.emptyCuspData U hCover
  have hz : (carrierSlots S.emptyCuspData U : ℤ)=(r : ℤ)+((S.emptyCuspData.internalEdges U).card : ℤ) := by
    exact_mod_cast h
  omega

/-- Literal complete source prefactor n P^(sigma-k)/product a0_j!, with the
inherited root volumes and all original cusp labels counted EXACTLY once.
Every actual edge, including a seam between two roots, loses one P power. -/
theorem actual_root_cusp_source_prefactor
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {r q : ℕ} (S : CutSkeleton r q) (a d : Fin q → ℕ) (U : Finset (Fin q))
    (g n : ℕ) (hn : 1 ≤ n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (a i) (S.degree i+d i))
    (hEuler : (∑ i, a i)+r+1=g+q) (hN : (∑ i∈U, d i)≤n)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0) ∈ U ∨ S.edgeVertex (e,1) ∈ U)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ sigma : Fin n → Fin q,
      if ((∀ i, Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) ∧
        (∀ i∈U, cutCuspHistogram sigma i=d i)) then (S.cutData a sigma).volumeProduct G x else 0)/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))/
        (∏ i∈U, ((d i).factorial : ℝ)))*
      (∏ i∈U, wpVolume G (a i) (S.degree i+d i)
        (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
          (2*Real.pi^2)^(dimension (a i) (S.degree i+d i)))*
      (PowerSeries.coeff (n-(∑ i∈U, d i))
        (∏ i∈Finset.univ\U, BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  rw [negative_edge_exponent S U hCover]
  exact actual_root_cusp_parent_ratio P G S a d U g n hn hParent hRoot hEuler hN x hx

end WP.V5.Stage1.RootedSkeleton
