import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Actual

/-! Complete joint kernels depend on selected-root profiles only on the
selected set. No exterior genus/cusp allocation is fixed or discarded. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.AHS2CurrentJoin
open WP.External WP.Critical WP.V5.Stage1.RootedGenus

/-- The original complete genus family fixes only the selected roots.
Equality outside that set is neither assumed nor used. -/
theorem complete_genus_profiles_congr {r q:ℕ} (S:CutSkeleton r q) (hS:S.Connected)
    (U:Finset (Fin q)) (h h':Fin q→ℕ) (hh:∀i∈U,h i=h' i) (g:ℕ):
    completeGenusFamily r U h g=completeGenusFamily r U h' g:=by
  ext a
  rw [completeGenusFamily_exact S hS,completeGenusFamily_exact S hS]
  have hi:(∀i∈U,a i=h i)↔∀i∈U,a i=h' i:=by
    constructor
    · intro ha i hi
      exact (ha i hi).trans (hh i hi)
    · intro ha i hi
      exact (ha i hi).trans (hh i hi).symm
  rw [hi]

/-- Root cusp histograms likewise constrain only original selected
vertices, while every individually labelled outside cusp remains summed. -/
theorem root_cusp_profiles_congr {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {r q:ℕ} (S:CutSkeleton r q) (U:Finset (Fin q)) (d d':Fin q→ℕ)
    (hd:∀i∈U,d i=d' i) (a:Fin q→ℕ) (n:ℕ) (x:Fin r→ℝ):
    rootCuspKernel P G S U d a n x=rootCuspKernel P G S U d' a n x:=by
  unfold rootCuspKernel
  apply Finset.sum_congr rfl
  intro sigma _hs
  have hi:(∀i∈U,cutCuspHistogram sigma i=d i)↔∀i∈U,cutCuspHistogram sigma i=d' i:=by
    constructor
    · intro ha i hi
      exact (ha i hi).trans (hd i hi)
    · intro ha i hi
      exact (ha i hi).trans (hd i hi).symm
  simp only [hi]

/-- Real equality of the SAME complete finite jointKernel under any
extension of its selected root profiles. This is valid before taking
positive parts, normalization or any asymptotic. -/
theorem joint_kernel_profiles_congr {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {r q:ℕ} (S:CutSkeleton r q) (hS:S.Connected) (U:Finset (Fin q))
    (h h' d d':Fin q→ℕ) (hh:∀i∈U,h i=h' i) (hd:∀i∈U,d i=d' i)
    (g n:ℕ) (x:Fin r→ℝ):
    jointKernel P G S U h d g n x=jointKernel P G S U h' d' g n x:=by
  unfold jointKernel
  rw [complete_genus_profiles_congr S hS U h h' hh]
  apply Finset.sum_congr rfl
  intro a _ha
  exact root_cusp_profiles_congr G S U d d' hd a n x

end WP.V5.AHS2CurrentJoin
