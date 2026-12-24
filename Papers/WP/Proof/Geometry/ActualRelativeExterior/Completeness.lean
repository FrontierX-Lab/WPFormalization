import Papers.WP.Proof.Geometry.ActualRelativeExterior.ComponentIndex

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry

/-- Local connectedness and the actual finite whole-circle frontier prove
EVERY frontier index occurs. No one-exterior-side/injectivity assumption is
made; distinct outside components may still require a separate proof. -/
theorem componentAttachmentIndex_surjective
    {X : Type} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
    (U : Set X) (hU : IsClosed U) {k : ℕ}
    (e : (Fin k × LoopCircle) ≃ₜ frontier U)
    (hA : ∀ p ∈ Uᶜ, ∃ i, closure (connectedComponentIn Uᶜ p) \
      connectedComponentIn Uᶜ p = indexedCircle e i) :
    Function.Surjective (componentAttachmentIndex U e hA) := by
  intro i
  obtain ⟨p, hp⟩ := indexedCircle_nonempty e i
  have hpF := indexedCircle_subset_frontier e i hp
  let O : Set X := (⋃ j : {j : Fin k // j ≠ i}, indexedCircle e j.val)ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite
    (fun j : {j : Fin k // j ≠ i} => (indexedCircle_isCompact e j.val).isClosed)).isOpen_compl
  have hpO : p ∈ O := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (indexedCircle_disjoint e j.val i j.property) hj hp
  obtain ⟨W, hWO, hW, hpW, hWconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) p O (hO.mem_nhds hpO)
  have hpcl : p ∈ closure Uᶜ := by
    have h := hpF
    rw [← frontier_compl U] at h
    exact frontier_subset_closure h
  obtain ⟨q, hqW, hqU⟩ := mem_closure_iff.mp hpcl W hW hpW
  let c := ConnectedComponents.mk (⟨q, hqU⟩ : {p : X // p ∉ U})
  let j := componentAttachmentIndex U e hA c
  refine ⟨c, ?_⟩
  by_contra hji
  let V := connectedComponentIn Uᶜ q
  have hV : IsOpen V := hU.isOpen_compl.connectedComponentIn
  have hfront : frontier V = indexedCircle e j := by
    rw [hV.frontier_eq]
    have h := componentAttachmentIndex_spec U e hA c
    rw [outsideComponent_mk U q hqU] at h
    exact h
  have hd : Disjoint (frontier V) W := by
    apply disjoint_left.mpr
    intro x hx hxW
    have hxj : x ∈ indexedCircle e j := hfront ▸ hx
    exact hWO hxW (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hWconn.isPreconnected
  have hclopen : IsClopen (Subtype.val ⁻¹' V : Set W) := isClopen_preimage_val hV hd
  have hne : (Subtype.val ⁻¹' V : Set W).Nonempty :=
    ⟨⟨q, hqW⟩, mem_connectedComponentIn hqU⟩
  have heq := hclopen.eq_univ hne
  have hpV : p ∈ V := by
    change (⟨p, hpW⟩ : W) ∈ (Subtype.val ⁻¹' V : Set W)
    rw [heq]
    exact mem_univ _
  have hpU : p ∈ U := hU.closure_eq ▸ frontier_subset_closure hpF
  exact connectedComponentIn_subset Uᶜ q hpV hpU

end WP.V5.Stage1.RelativeIncidence
