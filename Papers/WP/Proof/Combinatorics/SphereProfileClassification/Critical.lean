import Papers.WP.Proof.Combinatorics.SphereProfileClassification.Kernel
import Papers.WP.Proof.Combinatorics.LeadingCompact.Source
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
universe u v
namespace WP.V5.SphereProfile
open WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Local.SphereFamily

/-- Any actual critical root candidate forces the SAME sphere-compatible
root genera and full original graph Euler equality. -/
theorem critical_candidate_sphere_compatible {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hU:U.Nonempty)(h:Fin q→ℕ)
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (root:Fin q)(hr:root∈leadingCandidates S U h):
 (∀i∈U,h i=0)∧r+1=q:=by
 have hnot:=candidate_outside S U h root hr
 have hh:=candidate_actual_euler S hS U hU h hCover root hr 1 le_rfl
 have hZero:∀i∈U,h i=0:=by
  intro i hi
  have hEq:=hh.1 i hi
  have hne:i≠root:=by intro he;subst i;exact hnot hi
  simpa only [parentGenus,ite_eq_right hne] using hEq.symm
 have hSum:=parentGenus_sum root 1
 exact ⟨hZero,by omega⟩

/-- The source criticalModel is exactly zero whenever the original sphere
Euler/root data are incompatible, matching the actual zero jointKernel.
No positivity of cap volumes or division is used. -/
theorem critical_model_zero_of_sphere_incompatible (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)(h d:Fin q→ℕ)
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (hBad:¬((∀i∈U,h i=0)∧r+1=q))(x:Fin r→ℝ):
 criticalModel P G S U h d x=0:=by
 have hEmpty:leadingCandidates S U h=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro root hr
  exact hBad (critical_candidate_sphere_compatible S hS U hU h hCover root hr)
 simp only [criticalModel,hEmpty,Finset.sum_empty]

end WP.V5.SphereProfile
