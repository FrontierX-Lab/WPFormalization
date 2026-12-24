import Papers.WP.Proof.Combinatorics.RootedClasses.Kernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.CarrierCut

/-- The COMPLETE actual original root-constrained class sum has the exact
SOURCE n P^(sigma-k)/prod a0! exterior marked free-energy ratio. This sums
ALL admissible exterior genera and original cusp labels. It is a finite
same-G cut-volume identity, not decorated per-class WP/FN integration. -/
theorem actual_rooted_class_source_prefactor
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (hn : 1 ≤ n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈rootedClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n=
      if genusDeficit r q U h ≤ g ∧ (∑ i∈U, d i)≤n then
        ((n : ℝ)*(2*Real.pi^2)^(((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))/
          (∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (WP.V5.Stage1.BoundaryGraph.boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  rw [actual_rooted_class_sum_eq_joint T S U h hS hU hlarge d x hx]
  exact actual_joint_source_prefactor P G S hS U h d g n hn hParent hRoot hCover x hx

end WP.V5.Stage1.RootedClasses
