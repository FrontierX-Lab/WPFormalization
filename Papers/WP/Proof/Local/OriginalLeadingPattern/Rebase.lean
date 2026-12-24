import Papers.WP.Proof.Local.OriginalLeadingPattern.Shape
import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Volume
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window
import Papers.WP.Proof.Combinatorics.LeadingLimit.Amplitude

/-! Actual SAME-G root-volume cancellation, with the physical cusp-first
vector and the exact source P-dimension. No root I is replaced by volume. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.OriginalLeadingPattern
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Spectral
open WP.Task2.CoefficientsWindows
open WP.V5.RootRegularity WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.RootFunctional
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)

/-- The complete skeleton root factor is the SAME actual cusp-first WP
volume, divided by the source P-dimension. This retains every loop slot. -/
theorem source_root_volume_product (h a:ℕ)(st:WP.Stable h (a+k))
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀e,0≤x e):
 rootVolumeProduct P G (skeleton p) {root p} (fun _=>h) (fun _=>a) x=
 wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>x (edgeLab p e))))/
  (2*Real.pi^2)^dimension h (a+k):=by
 let gen:Fin (Fintype.card (Vertex p))→ℕ:=fun _=>h
 let sigma:Fin a→Fin (Fintype.card (Vertex p)):=fun _=>root p
 have hh:cutCuspHistogram sigma (root p)=a:=by
  simp [cutCuspHistogram_eq_card,sigma]

 have hst:WP.Stable (((skeleton p).cutData gen sigma).genus (root p))
  (((skeleton p).cutData gen sigma).boundaryCount (root p)):=by
   apply (stable_iff (skeleton p) gen sigma (root p)).mpr
   simpa only [gen,hh,WP.V5.GlobalAllocation.source_root_degree,Nat.add_comm] using st
 have h1:=actual_component_volume (skeleton p) P G gen sigma x hx (root p) hst
 have h2:=WP.V5.PatternComplete.source_root_volume p G gen sigma x hx hst
 rw [hh] at h1 h2
 have he:wpVolume G h ((skeleton p).degree (root p)+a)
  (extendBoundaryLengths ((skeleton p).degree (root p)+a) (physicalLengths (skeleton p) x (root p)))=
  wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>x (edgeLab p e)))):=h1.symm.trans h2
 unfold rootVolumeProduct
 rw [Finset.prod_singleton]
 change wpVolume G h ((skeleton p).degree (root p)+a)
  (extendBoundaryLengths ((skeleton p).degree (root p)+a) (physicalLengths (skeleton p) x (root p)))/
  (2*Real.pi^2)^dimension h ((skeleton p).degree (root p)+a)=_
 rw [he,WP.V5.GlobalAllocation.source_root_degree,Nat.add_comm k a]

/-- The original signed root I_f truly cancels ONLY its own actual root
volume. All test/radius/order parameters and the physical vector remain. -/
theorem original_root_volume_cancellation (F:FibreFamily G)(h a:ℕ)(st:WP.Stable h (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
  wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
  rootVolumeProduct P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val=
 sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f/
  (2*Real.pi^2)^dimension h (a+k):=by
 have hV:wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)≠0:=
  (actual_root_volume_positive h a k st (WP.V5.ExteriorSeries.positive_slots p)
   (sourceRootLengths p y).val (sourceRootLengths p y).property).ne'
 rw [source_root_volume_product p h a st y.val (fun e=>(y.property e).le)]
 change (_/_)*(_/_)=_
 dsimp only [sourceRootLengths] at *
 field_simp [hV]

end WP.V5.OriginalLeadingPattern
