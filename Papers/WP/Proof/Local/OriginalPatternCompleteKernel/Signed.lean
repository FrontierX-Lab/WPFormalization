import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Native
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Rebase

/-! Actual original I_f density is the complete native genus/cusp kernel
with its actual signed root rebase. All n, including zero, remain literal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Spectral WP.V5.RootFunctional WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.RootRegularity
variable {k n:ℕ}(p:SlotPattern k){P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- Exact ALL-ALLOCATION bridge for the original actual signed root, with
ONE physical Jacobian. The numerical complete kernel is written literally;
there is no substitute model, omitted cusp assignment or new premise. -/
theorem original_signed_density_complete_kernel (F:FibreFamily G)(g h a:ℕ)(hr:WP.Stable h (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 literalExteriorKernel (n:=n) p F g h a hr y R hR j hj f=
   (rootIntegralAt p F h a hr y R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏e,y.val e)*
   ((∑gen∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g,
     ∑sigma:Fin n→Fin (Fintype.card (Vertex p)),
       if ((∀v,WP.Stable (((skeleton p).cutData gen sigma).genus v)
           (((skeleton p).cutData gen sigma).boundaryCount v)) ∧
         (∀i∈({root p}:Finset _),cutCuspHistogram sigma i=a))
       then ((skeleton p).cutData gen sigma).volumeProduct G y.val else 0)/cuspVolume G g n):=by
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a hr
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 have he:=complete_native_volume_kernel p G g h a hr y (n:=n)
 rw [he,Finset.sum_div]
 have hs:=literal_kernel_eq_actual_volume_rebase (n:=n) F p g h a hr y R hR j hj f
 simpa only [mul_assoc,sourceRootLengths] using hs

end WP.V5.PatternComplete
