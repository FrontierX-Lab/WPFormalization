import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible
import Papers.WP.Proof.Local.TwoRootFixedEdgeRigidity.Actual

/-! Every physical edge of the independent decoder meets its two roots.
Together with the retained actual Euler/caps this rules out the spurious
two-vertex prefix before the coefficient-one catalogue law is applied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootNominal
open WP.V5.Stage1.TwoRootSplit WP.V5.Local.CutSlot WP.V5.Stage1.PairRigidity
open WP.V5.CutEdgeReindex WP.V5.GenuineChildCut WP.V5.RawFibre
variable {r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))

/-- Actual halfside coverage on the independent graph, retaining loops
and shared seams. The two root colours are the original slot blocks. -/
theorem independent_two_root_edge_cover :
    ∀v : Fin r,∃b : Fin 2,∃i : Fin 2,
      (twoRootSkeleton p e).edgeVertex (v,b)=selectedRoots p i:=by
  intro v
  obtain ⟨b,hb⟩:=skeleton_star p (e v)
  let A:=nominalCut p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) e
  have hA : A.edgeVertex (v,b)=root p:=hb
  let colour:=nominalSideColour p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) e
  by_cases hz : colour ⟨(v,b),hA⟩=0
  · refine ⟨b,0,?_⟩
    change (splitRoot A (root p) 0 0 colour (fun i=>Fin.elim0 i.val)).edgeVertex (v,b)=
      Fin.castSucc (root p)
    exact splitRoot_edge_first A (root p) 0 0 colour (fun i=>Fin.elim0 i.val) (v,b) hA hz
  · refine ⟨b,1,?_⟩
    change (splitRoot A (root p) 0 0 colour (fun i=>Fin.elim0 i.val)).edgeVertex (v,b)=
      Fin.last (Fintype.card (Vertex p))
    simp only [splitRoot,dite_eq_left hA,ite_eq_right hz]
    rfl

/-- No outside-degree, third-vertex or root-cover field is supplied. A
nonzero admissible actual kernel has at least three real vertices by its
original caps/Euler and the already proved positive outside-genus bound. -/
theorem admissible_kernel_nonzero_components_ge_three {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)
    (g M : ℕ) (hLarge : 2*(M+2)<g) {n : ℕ}
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (x : PositiveLengths r) (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hnz : admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q≠0) :
    3≤Fintype.card (Vertex p)+1:=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have hAd : ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p e).Connected:=by
    by_contra h
    dsimp only [E] at h
    exact hnz (by simp only [admissiblePositiveKernel,ite_eq_right h])
  have he : WP.V5.Stage1.PairCutCover.Eligible E M (selectedRoots p):=
    ⟨selectedRoots_injective p,hAd.2.1,independent_two_root_edge_cover p e⟩
  exact eligible_pair_components_ge_three E (selectedRoots p) he g hAd.1 hLarge

end WP.V5.Stage1.JointPositiveKernel
