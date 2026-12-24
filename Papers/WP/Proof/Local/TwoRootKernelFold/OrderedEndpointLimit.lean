import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedCoefficient
import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedEndpoint
import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage

/-! Uniform convergence of the original printed ordered-pair coefficient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Set Filter
open scoped BigOperators Classical Topology

namespace WP.V5.Stage1.PairKernelFold

open WP.External WP.Critical WP.RandomGeometry WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.JointPositiveKernel WP.V5.Local.SphereFamily

/-- In the dense cusp regime the actual finite-genus (Phi_g') ratio,
with the two original fixed ordered root factors, converges uniformly
on the physical edge box to the same critical graph weight. -/
theorem original_ordered_parent_coefficient_dense_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
    let a := d (selectedRoots p 0) + d (selectedRoots p 1)
    TendstoUniformlyOn (fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
      (jointKernel P G T U h d (gs i) (ns i) y.val / cuspVolume G (gs i) (ns i)) /
        (ns i : ℝ)^2)
      (fun y => criticalModel P G T U h d y.val) atTop
        {y | ∀ e, y.val e ∈ Icc (0 : ℝ) L₀} ∧
    TendstoUniformlyOn (fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
      (((ns i : ℝ)*(2*Real.pi^2)^((p.selfPairs : ℤ)-(k1 : ℤ)-(k2 : ℤ)) /
        ((d (selectedRoots p 0)).factorial * (d (selectedRoots p 1)).factorial)) *
        rootVolumeProduct P G T U h d y.val *
        (PowerSeries.coeff (ns i-a)
          (boundaryGraphSeries P G (outsideDegrees T U) (outsideLengths T U y.val) (gs i) D) /
          WP.realCoeff (iteratedDeriv 1 (WP.Phi P (gs i))) (ns i-1))) / (ns i : ℝ)^2)
      (fun y => criticalModel P G T U h d y.val) atTop
        {y | ∀ e, y.val e ∈ Icc (0 : ℝ) L₀} := by
  let T := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
  let D := genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)+1) U h
  let a := d (selectedRoots p 0) + d (selectedRoots p 1)
  have hne : selectedRoots p 0 ≠ selectedRoots p 1 :=
    fun he => (by decide : (0 : Fin 2) ≠ 1) (selectedRoots_injective p he)
  have hU : U.card = 2 := Finset.card_pair hne
  have hRoot (i) (hi : i ∈ U) : WP.Stable (h i) (T.degree i + d i) := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [T, first_degree, Nat.add_comm] using st0
    · simpa only [T, second_degree, Nat.add_comm] using st1
  have hCover (e) : T.edgeVertex (e,0) ∈ U ∨ T.edgeVertex (e,1) ∈ U := by
    obtain ⟨j,i,hi⟩ := independent_two_root_edge_cover p (Equiv.refl _) e
    have hm : selectedRoots p i ∈ U := by
      fin_cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hEdge : T.edgeVertex (e,j) ∈ U := hi.symm ▸ hm
    fin_cases j
    · exact Or.inl hEdge
    · exact Or.inr hEdge
  have hUniform := WP.V5.DenseTwoCarrier.actual_complete_dense_uniform P G
    T hConn U (Or.inr hU) hCover h d hRoot gs ns hg hd L₀ hL₀
  have hMapped := hUniform.comp (fun y : PositiveLengths (Fintype.card p.Edge) => y.val)
  simp only [hU, Function.comp_def] at hMapped
  dsimp only
  refine ⟨hMapped, hMapped.congr ?_⟩
  filter_upwards [hg.eventually_ge_atTop (max 2 (max D a)),
    hd.eventually_ge_atTop (1 : ℝ)] with i hgi hdi
  have hg2 : 2 ≤ gs i := (le_max_left _ _).trans hgi
  have hgD : D ≤ gs i := (le_max_left _ _).trans ((le_max_right _ _).trans hgi)
  have hga : a ≤ gs i := (le_max_right _ _).trans ((le_max_right _ _).trans hgi)
  have hgr : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
  have hnG : gs i ≤ ns i := by
    have hr := (le_div_iff₀ hgr).mp hdi
    rw [one_mul] at hr
    exact_mod_cast hr
  have hn : 1 ≤ ns i := by omega
  have hParent : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  intro y _
  have hRatio := original_ordered_pair_parent_coefficient_ratio (P := P) (G := G)
    p hConn h d (gs i) hn hParent (hga.trans hnG) st0 st1 y
  dsimp only at hRatio
  rw [ite_eq_left hgD] at hRatio
  exact congrArg (fun z : ℝ => z / (ns i : ℝ)^2) hRatio

end WP.V5.Stage1.PairKernelFold
