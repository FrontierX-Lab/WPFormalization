import Papers.WP.Proof.Coefficients.V5FixedGenusParent.Marks
import Papers.WP.Proof.External.Classical.FixedGenusBoundedBoundary
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.SingleMajorant
import Papers.WP.Proof.Marked.ExternalBoundaryContinuity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.FixedGenusParent
open WP WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.BoundaryGraph

/-- Actual boundary/cusp coefficient ratio is exactly the physical WP
volume ratio, with the same factorial and P normalization cancelled.
The unstable g=0,p=1/2 prefixes are not assigned artificial coefficients. -/
theorem boundary_coefficient_ratio_eq_volume (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g p j:ℕ)(hp:1≤p)(hj:3≤j)(L:Fin p→ℝ):
 boundaryCoefficient P G g p L j/realCoeff (iteratedDeriv p (Phi P g)) j=
  wpVolume G g (p+j) (extendBoundaryLengths (p+j) L)/cuspVolume G g (p+j):=by
 have hs:Stable g (p+j):=by unfold Stable;omega
 have hv:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g (p+j) hs (by omega)
 have hd:0<(2*Real.pi^2)^(dimension g (p+j))*(j.factorial:ℝ):=by positivity
 rw [boundaryCoefficient,ite_eq_left hs,cusp_coefficient_geometric P G g p j hs]
 field_simp

/-- The already approved HT input acts on the literal actual coefficient,
uniformly on its full fixed physical box, including zero boundary faces
and g=0,p=1/2 after the honest finite unstable prefix. -/
theorem actual_fixed_genus_boundary_ratio_uniform (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g p:ℕ)(hp:1≤p)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun j:ℕ=>fun L:Fin p→ℝ=>boundaryCoefficient P G g p L j/
   realCoeff (iteratedDeriv p (Phi P g)) j)
  (fun L=>∏i,boundaryFactor y₀ (L i)) atTop {L|∀i,L i∈Icc (0:ℝ) L0}:=by
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 obtain ⟨N,hN,hBound⟩:=WP.Geometry.Classical.fixed_genus_bounded_boundary P G g p L0 hL0
  (eps/2) (by positivity)
 filter_upwards [eventually_ge_atTop N] with j hj
 intro L hL
 have h:=hBound j hj L hL
 rw [←boundary_coefficient_ratio_eq_volume P G g p j hp (hN.trans hj) L] at h
 have hlt:=lt_of_le_of_lt h (by linarith:eps/2<eps)
 simpa only [Real.dist_eq,abs_sub_comm] using hlt

end WP.V5.FixedGenusParent
