import Papers.WP.Proof.Local.TwoRootKernelFold.Joint

/-! The true original root cap places BOTH inherited genus/cusp types in
one fixed finite box, independently of ambient genus/cusp count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSigned WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- Nonzero actual admissible weight derives BOTH source root stability
and the literal original caps; no type-range or stability result field. -/
theorem nonzero_admissible_root_specs (g M : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hnz : admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q≠0) :
    (2*a.1 (selectedRoots p 0)+
      cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)+k1≤M+2 ∧
      WP.Stable (a.1 (selectedRoots p 0))
        (cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)+k1)) ∧
    (2*a.1 (selectedRoots p 1)+
      cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)+k2≤M+2 ∧
      WP.Stable (a.1 (selectedRoots p 1))
        (cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)+k2)):=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have had : ((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i : Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤M+2) ∧
      (twoRootSkeleton p e).Connected:=by
    by_contra hn
    apply hnz
    dsimp only [E] at hn
    simp only [admissiblePositiveKernel,ite_eq_right hn]
  have hs : ∀v,WP.Stable (E.genus v) (E.boundaryCount v):=by
    by_contra hn
    apply hnz
    dsimp only [E] at had hn
    simp only [admissiblePositiveKernel,ite_eq_left had,independentPositiveKernel,dite_eq_right hn]
  have h0:=had.2.1 0
  have h1:=had.2.1 1
  have hb0 : E.boundaryCount (selectedRoots p 0)=cuspCount E (selectedRoots p 0)+k1:=
    independent_first_boundary_count p e a.1 a.2
  have hb1 : E.boundaryCount (selectedRoots p 1)=cuspCount E (selectedRoots p 1)+k2:=
    independent_second_boundary_count p e a.1 a.2
  change 2*a.1 (selectedRoots p 0)+E.boundaryCount (selectedRoots p 0)≤M+2 at h0
  change 2*a.1 (selectedRoots p 1)+E.boundaryCount (selectedRoots p 1)≤M+2 at h1
  rw [hb0] at h0
  rw [hb1] at h1
  change (2*a.1 (selectedRoots p 0)+cuspCount E (selectedRoots p 0)+k1≤M+2 ∧
      WP.Stable (a.1 (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1)) ∧
    (2*a.1 (selectedRoots p 1)+cuspCount E (selectedRoots p 1)+k2≤M+2 ∧
      WP.Stable (a.1 (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2))
  exact ⟨⟨by omega,stable_cusp_first E _ (independentFirstLab p e a.1 a.2) (hs _)⟩,
    ⟨by omega,stable_cusp_first E _ (independentSecondLab p e a.1 a.2) (hs _)⟩⟩

/-- Each actual nonzero joint allocation belongs to ONE ordered pair of
root genus/cusp types in the original fixed box. In particular the fixed-
type kernel limit is never promoted to a growing-type uniform assertion. -/
theorem finite_actual_root_type_partition (g M : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),
      if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
          (∀i,cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
        admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)=
      admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q:=by
  by_cases hnz : admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q=0
  · simp only [hnz,ite_self,Finset.sum_const_zero]
  · have hs:=nonzero_admissible_root_specs F g M p a e x R S hR hS j k hj hk f q hnz
    have hg0 : a.1 (selectedRoots p 0)<M+3:=by omega
    have hg1 : a.1 (selectedRoots p 1)<M+3:=by omega
    have hd0 : cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)<M+3:=by omega
    have hd1 : cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)<M+3:=by omega
    let t0 : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)):=
      ⟨![⟨a.1 (selectedRoots p 0),hg0⟩,⟨a.1 (selectedRoots p 1),hg1⟩],
       ![⟨cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0),hd0⟩,
         ⟨cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1),hd1⟩]⟩
    have ht0 : (∀i,a.1 (selectedRoots p i)=(t0.1 i).val) ∧
        (∀i,cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p i)=(t0.2 i).val):=by
      constructor <;> intro i <;> fin_cases i <;> rfl
    rw [Finset.sum_eq_single t0]
    · exact ite_eq_left ht0
    · intro t _ht hne
      apply ite_eq_right
      intro ht
      apply hne
      apply Prod.ext
      · funext i
        exact Fin.ext ((ht.1 i).symm.trans (ht0.1 i))
      · funext i
        exact Fin.ext ((ht.2 i).symm.trans (ht0.2 i))
    · simp

end WP.V5.Stage1.PairKernelFold
