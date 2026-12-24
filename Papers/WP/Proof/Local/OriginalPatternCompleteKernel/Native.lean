import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Sum

/-! Exact native complete-kernel condition used by the existing scalar
jointKernel. Connectedness, Euler, stability and all original labels stay
literal. No numerical limit is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Spectral WP.V5.RootFunctional
variable {k n:ℕ}(p:SlotPattern k)

theorem native_allocation_condition (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (sigma:Fin n→Fin (Fintype.card (Vertex p)))(a:ℕ):
 ((∀v,WP.Stable (((skeleton p).cutData gen sigma).genus v)
     (((skeleton p).cutData gen sigma).boundaryCount v)) ∧
   (∀i∈({root p}:Finset _),cutCuspHistogram sigma i=a))↔
 cutCuspHistogram sigma (root p)=a ∧
   (∀v,WP.Stable (gen v) ((skeleton p).degree v+cutCuspHistogram sigma v)):=by
 have hs:(∀v,WP.Stable (((skeleton p).cutData gen sigma).genus v)
     (((skeleton p).cutData gen sigma).boundaryCount v))↔
   (∀v,WP.Stable (gen v) ((skeleton p).degree v+cutCuspHistogram sigma v)):=by
   constructor
   · intro h v
     have hv:=h v
     rw [CutSkeleton.boundaryCount_cuspHistogram] at hv
     change WP.Stable (gen v) (cutCuspHistogram sigma v+(skeleton p).degree v) at hv
     simpa only [Nat.add_comm] using hv
   · intro h v
     rw [CutSkeleton.boundaryCount_cuspHistogram]
     change WP.Stable (gen v) (cutCuspHistogram sigma v+(skeleton p).degree v)
     simpa only [Nat.add_comm] using h v
 rw [hs]
 simp only [Finset.mem_singleton,forall_eq]
 exact and_comm

theorem complete_native_volume_kernel
 {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(g h a:ℕ)(hr:WP.Stable h (a+k))
 (y:WP.V5.GenuineChildCut.PositiveLengths (Fintype.card p.Edge)):
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a hr
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 (∑gen∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g,
   ∑sigma:Fin n→Fin (Fintype.card (Vertex p)),
     if ((∀v,WP.Stable (((skeleton p).cutData gen sigma).genus v)
         (((skeleton p).cutData gen sigma).boundaryCount v)) ∧
       (∀i∈({root p}:Finset _),cutCuspHistogram sigma i=a))
     then ((skeleton p).cutData gen sigma).volumeProduct G y.val else 0)=
   ∑E:ExteriorAllocation p g n h a,
     wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
       exteriorWeight (G:=G) p g h a E y:=by
 dsimp only
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a hr
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 rw [←complete_original_volume_kernel p g n h a G hr y]
 apply Finset.sum_congr rfl
 intro gen _
 apply Finset.sum_congr rfl
 intro sigma _
 simp only [native_allocation_condition p gen sigma a]

end WP.V5.PatternComplete
