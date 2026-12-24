import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Signed
import Papers.WP.Proof.Combinatorics.RootedGenus.GenusSum

/-! Literal source I_f and the existing complete native genus/cusp kernel.
No allocation, root-volume factor or physical Jacobian is replaced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.CompleteMean
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Spectral WP.V5.RootFunctional WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.RootRegularity
variable {k n:ℕ}(p:SlotPattern k){P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- ALL parent genus/cusp counts, including n=0; both sides remain the
original volume formula, without an n-1 coefficient convention. -/
theorem original_signed_density_jointKernel (F:FibreFamily G)(g h a:ℕ)(st:WP.Stable h (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalExteriorKernel (n:=n) p F g h a st y R hR j hj f=
 (rootIntegralAt p F h a st y R hR j hj f/
   wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
 (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val/cuspVolume G g n):=by
 simpa only [jointKernel,rootCuspKernel] using
  WP.V5.PatternComplete.original_signed_density_complete_kernel p F g h a st y R hR j hj f

/-- The actual signed density divided by n has its SAME-G I_f/V_root
rebase. Division at n=0 is kept literal; no fake coefficient extension. -/
theorem original_signed_density_div_cusps (F:FibreFamily G)(g h a:ℕ)(st:WP.Stable h (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalExteriorKernel (n:=n) p F g h a st y R hR j hj f/(n:ℝ)=
 (rootIntegralAt p F h a st y R hR j hj f/
   wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
 ((jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val/cuspVolume G g n)/(n:ℝ)):=by
 rw [original_signed_density_jointKernel p F g h a st y R hR j hj f]
 ring

end WP.V5.CompleteMean
