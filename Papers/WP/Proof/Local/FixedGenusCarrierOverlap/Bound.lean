import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.AllGenus
import Papers.WP.Proof.Local.DenseCarrierOverlap.Bound
import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Bound
import Papers.WP.Proof.Local.RootedOrbitLinear.Length

/-! True local boundedness of the actual complete kernel, including zero
length boundary faces, via its already proved finite WP polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.FixedOverlap
open WP.V5.DenseOverlap
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.CompleteMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{r n q:ℕ}

/-- Genuine eventually O(n) bound on the complete one-root ACTUAL cut
kernel on its full closed physical box. The constant is constructed
from the proved dense uniform limit, not supplied as a source bound. -/
theorem eventually_one_root_kernel_linear_cusp (S:CutSkeleton r q)(hS:S.Connected)
 (c:Fin q)(hCover:∀e:Fin r,S.edgeVertex (e,0)=c∨S.edgeVertex (e,1)=c)
 (h d:Fin q→ℕ)(hRoot:WP.Stable (h c) (S.degree c+d c))
 (g:ℕ)
 (W:ℝ)(hW:0≤W):
 ∃C:ℝ,0<C ∧∀ᶠm in Filter.atTop,∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) W)→
  jointKernel P G S {c} h d g m x/cuspVolume G g m≤C*(m:ℝ):=by
 have hRt:∀i∈({c}:Finset (Fin q)),WP.Stable (h i) (S.degree i+d i):=by
  intro i hi
  have he:i=c:=Finset.mem_singleton.mp hi
  subst i
  exact hRoot
 have hCov:∀e:Fin r,S.edgeVertex (e,0)∈({c}:Finset (Fin q))∨S.edgeVertex (e,1)∈({c}:Finset (Fin q)):=by
  intro e
  simpa only [Finset.mem_singleton] using hCover e
 have hu:=WP.V5.SpherePhysical.actual_complete_kernel_all_fixed_genus_uniform P G S hS {c}
  (Or.inl (Finset.card_singleton _)) h d hRt hCov g W hW
 simp only [Finset.card_singleton,pow_one] at hu
 obtain ⟨m0,hm0⟩:=Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)
 obtain ⟨D,hD,hBound⟩:=bounded_jointKernel_closed_box (G:=G) S {c} h d g m0 W
 refine ⟨D+3,by linarith,?_⟩
 filter_upwards [Filter.eventually_ge_atTop m0,Filter.eventually_ge_atTop (1:ℕ)] with m hm hnm
 intro x hx
 have hbox:x∈{x:Fin r→ℝ|∀e,x e∈Icc (0:ℝ) W}:=hx
 have hNear:|WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x-
    (jointKernel P G S {c} h d g m x/cuspVolume G g m)/(m:ℝ)|≤1:=by
  simpa only [Real.dist_eq] using (hm0 m hm x hbox).le
 have hNear0:|WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x-
    (jointKernel P G S {c} h d g m0 x/cuspVolume G g m0)/(m0:ℝ)|≤1:=by
  simpa only [Real.dist_eq] using (hm0 m0 le_rfl x hbox).le
 have hCrit:=abs_sub_abs_le_abs_sub (WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x)
  ((jointKernel P G S {c} h d g m0 x/cuspVolume G g m0)/(m0:ℝ))
 rw [abs_sub_comm] at hNear
 have hNow:=abs_sub_abs_le_abs_sub
  ((jointKernel P G S {c} h d g m x/cuspVolume G g m)/(m:ℝ))
  (WP.V5.Local.SphereFamily.criticalModel P G S {c} h d x)
 have hAbs:|(jointKernel P G S {c} h d g m x/cuspVolume G g m)/(m:ℝ)|≤D+3:=by
  linarith [hBound x hx]
 have hnp:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
 exact (div_le_iff₀ hnp).mp ((le_abs_self _).trans hAbs)

end WP.V5.FixedOverlap
