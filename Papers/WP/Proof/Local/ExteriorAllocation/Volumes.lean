import Papers.WP.Proof.Local.ExteriorAllocation.Allocation
import Papers.WP.Proof.Local.GlobalPatternAllocation.CuspLabels

/-! SAME actual exterior WP factors, in the original block order and
cusp-first physical vectors. No permutation of arbitrary G fibres is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.ExteriorSource
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.GlobalAllocation WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows WP.V5.Spectral
variable {n k:ℕ}(p:SlotPattern k)
 (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (q:Fin (Fintype.card (Vertex p))→₀ℕ)
 (stq:∀v,WP.Stable (gen v) ((skeleton p).degree v+q v))
 {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

include stq in
/-- The entire original exterior WP product is exactly its block product.
Both occurrences use SAME G, all actual slots and physical edge lengths. -/
theorem histogram_exterior_product
 (sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=q})
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0≤x i) :
 (∏v∈Finset.univ.erase (root p),wpVolume G (gen v) ((skeleton p).degree v+q v)
   (extendBoundaryLengths ((skeleton p).degree v+q v) (physicalLengths (skeleton p) x v)))=
 ∏b:Block p,wpVolume G (gen (outer p b)) (q (outer p b)+b.val.card)
   (carrierBoundaryLengths (q (outer p b))
     (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val))) := by
 rw [prod_outside_blocks p]
 apply Finset.prod_congr rfl
 intro b _hb
 let D:=(skeleton p).cutData gen sigma.val
 have hc:cuspCount D (outer p b)=q (outer p b):=by
   calc
    _=Fintype.card {i:Fin n //sigma.val i=outer p b}:=cuspCount_eq D (outer p b)
    _=cutCuspHistogram sigma.val (outer p b):=(cutCuspHistogram_eq_card sigma.val (outer p b)).symm
    _=q (outer p b):=congrArg (fun q=>q (outer p b)) sigma.property
 have h1:=actual_component_volume (skeleton p) P G gen sigma.val x hx (outer p b)
   (label_stable p gen q stq sigma (outer p b))
 rw [sigma.property] at h1
 have h2:=exterior_volume p gen sigma.val b G x hx
   (label_stable p gen q stq sigma (outer p b))
 change wpVolume G (gen (outer p b)) _ _ = _ at h2
 change wpVolume G (gen (outer p b)) _ _ = _ at h1
 change cuspCount ((skeleton p).cutData gen sigma.val) (outer p b)=q (outer p b) at hc
 rw [hc] at h2
 exact h1.symm.trans h2

end WP.V5.ExteriorSource
