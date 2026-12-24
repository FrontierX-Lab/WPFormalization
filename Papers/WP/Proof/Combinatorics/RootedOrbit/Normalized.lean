import Papers.WP.Proof.Combinatorics.RootedOrbit.OrbitSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedOrbit
open WP.External WP.Critical WP.Task2.CoefficientsWindows WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.CarrierCut

/-- The normalized actual ORIGINAL finite orbit volume sum is bounded by
the exact source coefficient ratio. This is a class-kernel comparison,
not a decorated integration formula or an asymptotic estimate. -/
theorem actual_orbit_normalized_coefficient_bound
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (F : Finset (CutGraphOrbits.Orbits T S (g:=g) (n:=n)))
    (U : Finset (Fin q)) (h d : Fin q → ℕ)
    (hRoots : ∀ o∈F, ∀ i∈U, (CutGraphOrbits.allocation T S o).1 i=h i)
    (hCusps : ∀ o∈F, ∀ i∈U, cutCuspHistogram (CutGraphOrbits.allocation T S o).2 i=d i)
    (hn : 1≤n) (hParent : Stable g n)
    (hRoot : ∀ i∈U, Stable (h i) (S.degree i+d i))
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) :
    (∑ o∈F, (T.cut o.val).volumeProduct G x)/cuspVolume G g n≤
      if genusDeficit r q U h≤g ∧ (∑ i∈U, d i)≤n then
        ((n : ℝ)*(2*Real.pi^2)^(((S.emptyCuspData.internalEdges U).card : ℤ)-(carrierSlots S.emptyCuspData U : ℤ))/
          (∏ i∈U, ((d i).factorial : ℝ)))*rootVolumeProduct P G S U h d x*
        (PowerSeries.coeff (n-(∑ i∈U, d i))
          (boundaryGraphSeries P G (outsideDegrees S U) (outsideLengths S U x) g (genusDeficit r q U h))/
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))
      else 0 := by
  have hncv : 0≤cuspVolume G g n := ENNReal.toReal_nonneg
  calc
    _ ≤ jointKernel P G S U h d g n x/cuspVolume G g n :=
      div_le_div_of_nonneg_right (actual_orbit_sum_le_joint P G H T S hS F U h d hRoots hCusps x hx) hncv
    _ = _ := actual_joint_source_prefactor P G S hS U h d g n hn hParent hRoot hCover x hx

end WP.V5.Stage1.RootedOrbit
