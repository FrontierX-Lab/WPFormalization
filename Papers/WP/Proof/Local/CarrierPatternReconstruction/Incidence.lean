import Papers.WP.Proof.Local.CarrierPatternReconstruction.Vertices

/-! Exact physical half-edge incidence of the recovered original pattern.
Loop orientations are retained rather than suppressed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)

def rootSlot : (recovered D c lab hExterior).Edge→Fin k
  | Sum.inl s=>(pairLab (recovered D c lab hExterior) s 0).val
  | Sum.inr i=>i.val

def rootGerm (e:(recovered D c lab hExterior).Edge) : Fin 2 :=
  (lab (rootSlot D c lab hExterior e)).val.2

def rawFlip (e:(recovered D c lab hExterior).Edge) : Bool :=
  rootGerm D c lab hExterior e==1

lemma flip_zero (e:(recovered D c lab hExterior).Edge) :
    (if rawFlip D c lab hExterior e then (0:Fin 2).rev else 0)=rootGerm D c lab hExterior e := by
  unfold rawFlip
  generalize rootGerm D c lab hExterior e=b
  fin_cases b <;> decide

lemma flip_one (e:(recovered D c lab hExterior).Edge) :
    (if rawFlip D c lab hExterior e then (1:Fin 2).rev else 1)=(rootGerm D c lab hExterior e).rev := by
  unfold rawFlip
  generalize rootGerm D c lab hExterior e=b
  fin_cases b <;> decide

lemma rootSlot_physical_edge
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (e:(recovered D c lab hExterior).Edge) :
    edgeOf D c lab (rootSlot D c lab hExterior e)=physicalEdgeEquiv D c lab hExterior hStar e := by
  cases e with
  | inl s=>exact physicalEdgeEquiv_pair_mem D c lab hExterior hStar s (pairLab_mem _ s 0)
  | inr i=>rfl

lemma physical_root_incidence
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (e:(recovered D c lab hExterior).Edge) :
    D.edgeVertex (physicalEdgeEquiv D c lab hExterior hStar e,rootGerm D c lab hExterior e)=c := by
  rw [←rootSlot_physical_edge D c lab hExterior hStar e]
  exact (lab (rootSlot D c lab hExterior e)).property

/-- The COMPLETE reconstructed graph has the same physical incidence at
BOTH ends of EVERY edge. Source and ambient edge labels are related by the
actual edge bijection; individual orientation reversals remain explicit. -/
theorem raw_physical_incidence
    (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (e:(recovered D c lab hExterior).Edge) (b:Fin 2) :
    vertexMap D c lab hExterior (rawVertex (recovered D c lab hExterior) (e,b))=
      D.edgeVertex (physicalEdgeEquiv D c lab hExterior hStar e,
        if rawFlip D c lab hExterior e then b.rev else b) := by
  cases e with
  | inl s=>
    change c=D.edgeVertex (_, _)
    exact (physicalEdgeEquiv_loop_root D c lab hExterior hStar s _).symm
  | inr i=>
    by_cases hb:b=0
    · subst b
      rw [flip_zero D c lab hExterior (Sum.inr i),rawVertex_zero]
      exact (physical_root_incidence D c lab hExterior hStar _).symm
    · have hb1:b=1:=by omega
      subst b
      rw [flip_one D c lab hExterior (Sum.inr i),rawVertex_external_one]
      change blockVertex D c lab hExterior (blockOf (recovered D c lab hExterior) i)=_
      rw [blockVertex_of_external]
      rfl
end WP.V5.CarrierRecords
