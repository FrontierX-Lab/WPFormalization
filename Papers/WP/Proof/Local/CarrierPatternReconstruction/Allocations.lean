import Papers.WP.Proof.Local.CarrierPatternReconstruction.Reconstruction

/-! The reconstructed record carries the original ACTUAL genus/cusp
allocation, derived by the existing exact cut Euler and stability proofs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRecords
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hExterior : ∃i:Fin k,oppositeVertex D c lab i≠c)
  (hConnected:D.ConnectedWithin Finset.univ)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)

lemma blockVertex_canonical (b:Block (recovered D c lab hExterior)) :
    blockVertex D c lab hExterior b=CutSlot.blockVertex D c lab b := rfl

@[simp] lemma vertexIndexEquiv_outer (b:Block (recovered D c lab hExterior)) :
    vertexIndexEquiv D c lab hExterior hConnected hStar (outer (recovered D c lab hExterior) b)=
      CutSlot.blockVertex D c lab b := by
  unfold vertexIndexEquiv outer
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

@[simp] lemma genusData_outer (b:Block (recovered D c lab hExterior)) :
    genusData D c lab hExterior hConnected hStar (outer (recovered D c lab hExterior) b)=
      CutSlot.blockGenus D c lab b := by
  change D.genus (vertexIndexEquiv D c lab hExterior hConnected hStar (outer (recovered D c lab hExterior) b))=_
  rw [vertexIndexEquiv_outer]
  rfl

/-- Every INDIVIDUAL cusp label, not only its cardinality, is matched. -/
def cuspFibreEquiv (v:Fin (Fintype.card (Vertex (recovered D c lab hExterior)))) :
    {i:Fin n //cuspData D c lab hExterior hConnected hStar i=v}≃
    {i:Fin n //D.cuspVertex i=vertexIndexEquiv D c lab hExterior hConnected hStar v} :=
  (Equiv.refl (Fin n)).subtypeEquiv (by
    intro i
    simp only [Equiv.refl_apply]
    constructor
    · intro hi
      rw [←hi,cuspData_actual]
    · intro hi
      apply (vertexIndexEquiv D c lab hExterior hConnected hStar).injective
      rw [cuspData_actual,hi])

include hConnected hStar

theorem reconstructed_admissible (g:ℕ)
    (hStable:∀v:Fin D.components,WP.Stable (D.genus v) (D.boundaryCount v))
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components) :
    (recovered D c lab hExterior).AdmissibleAllocation g n (D.genus c) (cuspCount D c)
      (fun b=>D.genus (blockVertex D c lab hExterior b))
      (fun b=>cuspCount D (blockVertex D c lab hExterior b)) :=
  CutSlot.admissibleAllocation D c lab hStar hConnected hStable hExterior g hEuler

/-- The exterior is produced under the original topological large-genus
condition; it is not asserted for every arbitrary finite carrier. -/
theorem exists_recovered_admissible (g:ℕ)
    (hStable:∀v:Fin D.components,WP.Stable (D.genus v) (D.boundaryCount v))
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge:D.genus c+k<g) :
    ∃he:∃i:Fin k,oppositeVertex D c lab i≠c,
      (recovered D c lab he).AdmissibleAllocation g n (D.genus c) (cuspCount D c)
        (CutSlot.blockGenus D c lab) (CutSlot.blockCusps D c lab) :=
  CutSlot.large_genus_admissibleAllocation D c lab hStar hConnected hStable g hEuler hLarge
end WP.V5.CarrierRecords
