import Papers.WP.Proof.Local.TwoCarrierExactWP.RootGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Local.Representation
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.JointCodeFibres
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PositivePairSource

/-- The NONZERO original admissible kernel forces actual eligibility of its
original root pair. Ineligible/wrong-degree roots contribute exactly zero,
not merely a nonnegative remainder that may be dropped in an upper bound. -/
theorem normal_eligible_of_kernel_nonzero {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){g n r k1 k2:ℕ}(D:MulticurveCutData n r)
    (rho:Fin 2→Fin D.components)(M:ℕ)(p:SlotPattern (k1+k2))
    (N:NormalMatching D (rho 0) (rho 1) p)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)
    (hnz:admissiblePositiveKernel F g M p
      (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
      (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
      x R S hR hS j k hj hk f q≠0):
    WP.V5.Stage1.PairCutCover.Eligible D M rho := by
  let a:=completeAllocationMatchingEquiv D (rho 0) (rho 1) p N
  let E:=(twoRootSkeleton p a.2.1).cutData a.1.1 a.1.2
  let rd:Fin 2→Fin D.components:=fun i=>if i=0 then rho 0 else rho 1
  have hcap:∀i:Fin 2,2*E.genus (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2:=by
    have hAd:((∑v,a.1.1 v)+r+1=g+(Fintype.card (Vertex p)+1))∧
      (∀i:Fin 2,2*a.1.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2)∧
      (twoRootSkeleton p a.2.1).Connected:=by
      by_contra h
      dsimp only [E,a] at h
      exact hnz (by simp only [admissiblePositiveKernel,ite_eq_right h])
    exact hAd.2.1
  have hcapD:=rooted_matching_type_cap E D (selectedRoots p) rd
    (rootedSymmEquiv D E rd (selectedRoots p) a.2.2) M hcap
  have hcov:=rooted_edge_cover_back D E rd (selectedRoots p) a.2.2
    (independent_two_root_edge_cover p a.2.1)
  have hrd:rd=rho:=two_root_function_eta D rho
  have hInj:Function.Injective rd:=by
    intro i j hij
    apply selectedRoots_injective p
    exact (a.2.2.property i).symm.trans ((congrArg a.2.2.val.vertexEquiv hij).trans (a.2.2.property j))
  rw [hrd] at hInj hcapD hcov
  exact ⟨hInj,hcapD,hcov⟩

end WP.V5.Stage1.TwoCarrierExactWP
