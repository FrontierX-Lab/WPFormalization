import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Source
import Papers.WP.Proof.Local.TwoRootKernelFold.FiniteFold

/-! The actual nonzero allocation determines ONE pair of finite inherited
types. The box follows from original root complexity, never a new field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.V5.Spectral WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold WP.V5.AHJointKernel
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  (M:HuangBorderedModuliFamily.{u,v,w} G)

/-- Both original inherited genus/cusp/positive-boundary types are stable
and inside the original cap when the actual AH allocation is nonzero. -/
theorem nonzero_orbital_root_specs (g m:ℕ) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S:ℝ) (hnz:admissibleOrbitalKernel M g m p a e x f q T S≠0):
    (2*a.1 (selectedRoots p 0)+cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)+k1≤ m+2 ∧
      WP.Stable (a.1 (selectedRoots p 0))
        (cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)+k1)) ∧
    (2*a.1 (selectedRoots p 1)+cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)+k2≤ m+2 ∧
      WP.Stable (a.1 (selectedRoots p 1))
        (cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)+k2)):=by
  let E:=(twoRootSkeleton p e).cutData a.1 a.2
  have had:((∑v,a.1 v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*a.1 (selectedRoots p i)+E.boundaryCount (selectedRoots p i)≤ m+2) ∧
      (twoRootSkeleton p e).Connected:=by
    by_contra hn
    apply hnz
    dsimp only [E] at hn
    simp only [admissibleOrbitalKernel,ite_eq_right hn]
  have hs:∀i,WP.Stable (E.genus i) (E.boundaryCount i):=by
    by_contra hn
    apply hnz
    dsimp only [E] at had hn
    simp only [admissibleOrbitalKernel,ite_eq_left had,independentOrbitalKernel,dite_eq_right hn]
  have h0:=had.2.1 0
  have h1:=had.2.1 1
  rw [independent_first_boundary_count p e a.1 a.2] at h0
  rw [independent_second_boundary_count p e a.1 a.2] at h1
  exact ⟨⟨by simpa only [Nat.add_assoc] using h0,independent_first_boundary_count p e a.1 a.2 ▸hs _⟩,
    ⟨by simpa only [Nat.add_assoc] using h1,independent_second_boundary_count p e a.1 a.2 ▸hs _⟩⟩

/-- Exact finite partition of the actual allocation weight. Every
original labelled cusp assignment is retained and counted only once. -/
theorem finite_actual_orbital_type_partition (g m:ℕ) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S:ℝ):
    (∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
      if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
          (∀i,cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
        admissibleOrbitalKernel M g m p a e x f q T S else 0)=
      admissibleOrbitalKernel M g m p a e x f q T S:=by
  by_cases hz:admissibleOrbitalKernel M g m p a e x f q T S=0
  · simp only [hz,ite_self,Finset.sum_const_zero]
  · have hs:=nonzero_orbital_root_specs M g m p a e x f q T S hz
    have hg0:a.1 (selectedRoots p 0)< m+3:=by omega
    have hg1:a.1 (selectedRoots p 1)< m+3:=by omega
    have hd0:cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0)< m+3:=by omega
    have hd1:cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1)< m+3:=by omega
    let t0:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)):=
      ⟨![⟨a.1 (selectedRoots p 0),hg0⟩,⟨a.1 (selectedRoots p 1),hg1⟩],
       ![⟨cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 0),hd0⟩,
         ⟨cuspCount ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p 1),hd1⟩]⟩
    have ht0:(∀i,a.1 (selectedRoots p i)=(t0.1 i).val) ∧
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

end WP.V5.AHJointAllocation
