import Papers.WP.Proof.Combinatorics.AnchoredLeading.Kernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredLeading
open WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.RootedSkeleton

/-- The ACTUAL original genus-anchored class sum is the complete original
cusp-label coefficient, with the literal n! and unstable-zero convention.
No class counting or normalization is postulated. -/
theorem actual_class_cusp_series
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (a : Fin q → ℕ)
    (root : Fin q) (m : ℕ) (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (hEuler : (∑ i, a i)+r+1=g+q) (U : Finset (Fin q)) (d : Fin q → ℕ)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S a U d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)=
      (n.factorial : ℝ)*PowerSeries.coeff n
        (∏ i, fixedRootSeries U d (fun i => rawBoundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) i) := by
  rw [actual_root_class_sum_eq_kernel T S a hS root m hm hroot hz hEuler U d x hx]
  exact actual_root_cusp_label_sum P G S a d U n x hx

/-- Exact source n P^(sigma-k)/product a0! ratio for ACTUAL original
anchored classes and SAME-G root/outside WP volumes. All original cusp/edge
labels and named genera are retained; no decorated per-class MI is assumed. -/
theorem actual_class_source_prefactor
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (a : Fin q → ℕ)
    (root : Fin q) (m : ℕ) (hm : 1 ≤ m) (hroot : a root=m) (hz : ∀ c, c≠root → a c=0)
    (hEuler : (∑ i, a i)+r+1=g+q) (U : Finset (Fin q)) (d : Fin q → ℕ)
    (hn : 1≤n) (hParent : Stable g n) (hRoots : ∀ i∈U, Stable (a i) (S.degree i+d i))
    (hN : (∑ i∈U, d i)≤n)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S a U d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))/
        (∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U a d x*
      (PowerSeries.coeff (n-(∑ i∈U, d i))
        (∏ i∈Finset.univ\U, WP.V5.Stage1.BoundaryGraph.boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  rw [actual_root_class_sum_eq_kernel T S a hS root m hm hroot hz hEuler U d x hx]
  exact actual_root_cusp_source_prefactor P G S a d U g n hn hParent hRoots hEuler hN hCover x hx

end WP.V5.Stage1.AnchoredLeading
