import Papers.WP.Proof.Local.CarrierRootAutomorphisms.Automorphisms
import Papers.WP.Proof.Local.SlotPatternQuotient.LoopIndex

/-! The exact full-orbifold factor on a genuine star. Vertex fixation is
proved here for this T-free descriptor. Every independent loop flip remains. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRootAut
open WP.External WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r k : ℕ} (D:MulticurveCutData n r) (c:Fin D.components)
  (lab:Fin k≃CarrierSide D c)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
  (hconn:D.ConnectedWithin Finset.univ) (g:ℕ)
  (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge:2*D.genus c+k<g)
include lab hStar hconn g hEuler hLarge

theorem flipPreserves_iff_loop (b:Fin r→Bool) :
    D.FlipPreserves b ↔ ∀e,b e=true→e∈loopEdges D :=by
  constructor
  · rintro ⟨v,hg,hc,he⟩ e hb
    let a:D.Isomorphism D:=⟨v,b,hg,hc,he⟩
    have hfix:=automorphism_vertices_fixed D c lab hStar hconn g hEuler hLarge a
    have h:=a.edge_eq e 0
    rw [hfix] at h
    change D.edgeVertex (e,0)=D.edgeVertex (e,if b e then (0:Fin 2).rev else 0) at h
    rw [hb] at h
    exact (mem_loopEdges D e).mpr h
  · intro hb
    refine ⟨Equiv.refl _,(fun _=>rfl),(fun _=>rfl),?_⟩
    intro e j
    cases he:b e with
    | false=>simp only [Equiv.refl_apply,Bool.false_eq_true,ite_false]
    | true=>
      have hl:=(mem_loopEdges D e).mp (hb e he)
      fin_cases j
      · change D.edgeVertex (e,0)=D.edgeVertex (e,1)
        exact hl
      · change D.edgeVertex (e,1)=D.edgeVertex (e,0)
        exact hl.symm

theorem orientationIndex_eq_self_power :
    D.orientationStabilizerIndex=2^(selfEdges D c).card :=by
  rw [orientationIndex_eq_loop_power D (flipPreserves_iff_loop D c lab hStar hconn g hEuler hLarge),
    loopEdges_eq_selfEdges D c hStar]

/-- This is the actual root-preserving flip index, not a requested
invariance field added to a classical WP law. -/
def rootedOrientationIndex : ℕ :=
  Nat.card {b:Fin r→Bool // ∃a:D.Isomorphism D,a.flip=b∧a.vertexEquiv c=c}

theorem rootedOrientationIndex_eq_unrooted :
    rootedOrientationIndex D c=D.orientationStabilizerIndex :=by
  unfold rootedOrientationIndex MulticurveCutData.orientationStabilizerIndex
  exact Nat.card_congr ((Equiv.refl (Fin r→Bool)).subtypeEquiv (by
    intro b
    exact (flipPreserves_root_witness D c lab hStar hconn g hEuler hLarge b).symm))

theorem rootedOrientationIndex_eq_self_power :
    rootedOrientationIndex D c=2^(selfEdges D c).card :=by
  rw [rootedOrientationIndex_eq_unrooted D c lab hStar hconn g hEuler hLarge,
    orientationIndex_eq_self_power D c lab hStar hconn g hEuler hLarge]
end WP.V5.CarrierRootAut
