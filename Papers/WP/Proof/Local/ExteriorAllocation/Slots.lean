import Papers.WP.Proof.Local.RecoveredSignedKernel.RootFactorization
import Papers.WP.Proof.Local.CutSlot.BoundaryCounts

/-! Exact original exterior block boundary slots and cusp-first WP volume
vectors, including all root loop germs and original cusp labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.ExteriorSource
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary WP.V5.Spectral
variable {n k:ℕ}(p:SlotPattern k)
 (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (sigma:Fin n→Fin (Fintype.card (Vertex p)))(b:Block p)
local notation "D"=>CutSkeleton.cutData (skeleton p) gen sigma
local notation "L"=>labData p gen sigma

def blockEnum : Fin b.val.card≃{i:Fin k //i∈b.val} :=
 (Fintype.equivFinOfCardEq (Fintype.card_coe b.val)).symm

/-- EVERY exterior formal slot is the opposite side of its ORIGINAL
labelled root slot. There is no arbitrary boundary completion or order. -/
def exteriorLab : Fin b.val.card≃CarrierSide D (outer p b) :=
 let e:{i:Fin k //i∈b.val}≃{i:Fin k //i∈outerFiber D (root p) L (outer p b)}:=
   (Equiv.refl (Fin k)).subtypeEquiv (by intro i;rw [outerFiber_original];rfl)
 (blockEnum p b).trans (e.trans (outsideSideEquiv D (root p) L (skeleton_star p)
   (outer p b) (outer_ne_root p b)).symm)

/-- Exact positive boundary count of each original block. -/
theorem exterior_degree : (skeleton p).degree (outer p b)=b.val.card := by
 have h:=Fintype.card_congr (exteriorLab p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i) b)
 simp only [Fintype.card_fin] at h
 change b.val.card=(skeleton p).degree (outer p b) at h
 exact h.symm

/-- The actual exterior side uses exactly the original root-slot length. -/
theorem exterior_slot_length (x:Fin (Fintype.card p.Edge)→ℝ)(i:Fin b.val.card) :
 x (edgeOf D (outer p b) (exteriorLab p gen sigma b) i)=
   p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val) := by
 rw [source_slot_length p gen sigma x]
 apply congrArg x
 unfold edgeOf exteriorLab
 simp only [Equiv.trans_apply,Equiv.subtypeEquiv_apply,
   outsideSideEquiv,Equiv.refl_apply]
 rfl

/-- Full cusp-first exterior vector in the source's original block order. -/
theorem exterior_boundary_vector (x:Fin (Fintype.card p.Edge)→ℝ) :
 (D).boundaryLengths x (outer p b)∘cuspFirstOrdering D (outer p b) (exteriorLab p gen sigma b)=
   carrierBoundaryLengths (cuspCount D (outer p b))
     (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val)) := by
 rw [boundary_lengths_cusp_first]
 congr 1
 funext i
 exact exterior_slot_length p gen sigma b x i

/-- The SAME actual exterior WP volume has the source's full cusp-first
block vector. Only the proved stable volume dictionary is used. -/
theorem exterior_volume {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0≤x i)
 (st:WP.Stable ((D).genus (outer p b)) ((D).boundaryCount (outer p b))) :
 wpVolume G ((D).genus (outer p b)) ((D).boundaryCount (outer p b)) ((D).boundaryLengths x (outer p b))=
 wpVolume G (gen (outer p b)) (cuspCount D (outer p b)+b.val.card)
   (carrierBoundaryLengths (cuspCount D (outer p b))
     (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val))) := by
 have h:=actual_wp_volume_reindex P G ((D).genus (outer p b)) _ _ ((D).boundaryLengths x (outer p b))
   (cuspFirstOrdering D (outer p b) (exteriorLab p gen sigma b)) st
   (actual_boundary_lengths_nonneg D (outer p b) x hx)
 rw [exterior_boundary_vector] at h
 exact h.symm

end WP.V5.ExteriorSource
