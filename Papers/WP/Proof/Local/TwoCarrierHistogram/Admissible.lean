import Papers.WP.Proof.Local.TwoCarrierHistogram.Kernel
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairHistogram
open WP.External WP.Critical WP.V5.Local WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.JointPositiveKernel WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))(e:Fin r≃Fin (Fintype.card p.Edge))
 (h:Fin (Fintype.card (Vertex p)+1)→ℕ)
 (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- The original Euler/connectivity/two-root cap tests in histogram
coordinates; all normal data and finite-genus constraints are unchanged. -/
def histogramAdmissiblePositiveKernel:ℝ≥0∞:=
  if ((∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
      (∀i:Fin 2,2*h (selectedRoots p i)+
        ((twoRootSkeleton p e).degree (selectedRoots p i)+a (selectedRoots p i))≤M+2) ∧
      (twoRootSkeleton p e).Connected then
    histogramPositiveKernel F p e h a x R S hR hS j k hj hk f q
  else 0

/-- The SAME individually-labelled admissible kernel is exactly its
histogram expression, including all invalid zero branches. -/
theorem admissible_kernel_eq_histogram
    (cs:Fin n→Fin (Fintype.card (Vertex p)+1)):
    admissiblePositiveKernel F g M p (h,cs) e x R S hR hS j k hj hk f q=
      histogramAdmissiblePositiveKernel F g M p e h (cutCuspHistogram cs) x R S hR hS j k hj hk f q:=by
  have hb (i:Fin 2):((twoRootSkeleton p e).cutData h cs).boundaryCount (selectedRoots p i)=
      (twoRootSkeleton p e).degree (selectedRoots p i)+cutCuspHistogram cs (selectedRoots p i):=by
    rw [CutSkeleton.boundaryCount_cuspHistogram,Nat.add_comm]
  have hg:
      (((∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
        (∀i:Fin 2,2*h (selectedRoots p i)+
          ((twoRootSkeleton p e).cutData h cs).boundaryCount (selectedRoots p i)≤M+2) ∧
        (twoRootSkeleton p e).Connected) ↔
      (((∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1)) ∧
        (∀i:Fin 2,2*h (selectedRoots p i)+
          ((twoRootSkeleton p e).degree (selectedRoots p i)+cutCuspHistogram cs (selectedRoots p i))≤M+2) ∧
        (twoRootSkeleton p e).Connected):=by
    simp only [hb]
  unfold admissiblePositiveKernel histogramAdmissiblePositiveKernel
  split_ifs with h0 h1 h1
  · exact independent_kernel_eq_histogram F p e h x R S hR hS j k hj hk f q cs
  · exact False.elim (h1 (hg.mp h0))
  · exact False.elim (h0 (hg.mpr h1))
  · rfl

end WP.V5.Stage1.PairHistogram
