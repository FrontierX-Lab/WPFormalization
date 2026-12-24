import Papers.WP.Proof.Critical.ActualTupleCut.ClusterBudgets

/-! One physical catalogue from ALL active cluster formal sides and isolated
original tuple curves. Repeated shadows are deduplicated only at the final
edge-image map; the complete side-index type is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualTupleCut
open Set Finset WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint FinitePrimitive
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (Γ : Fin r→B.curves.Primitive)
  (hi : Function.Injective Γ)

abbrev FormalSide := Σa : ActiveCurveCluster B Γ,Fin (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.model.boundaries

def formalSideProjection (s : FormalSide B hc l Γ hi) : B.curves.Primitive :=
  (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi s.1).piece.primitiveProjection ((activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi s.1).piece.boundary.curve s.2)

def allSlotIndices : Finset (FormalSide B hc l Γ hi ⊕ Fin r) :=
  Finset.univ.disjSum (isolatedIndices B Γ)

def slotPrimitive : FormalSide B hc l Γ hi ⊕ Fin r→B.curves.Primitive :=
  Sum.elim (formalSideProjection B hc l Γ hi) Γ

def globalCatalogue : Finset B.curves.Primitive :=
  (allSlotIndices B hc l Γ hi).image (slotPrimitive B hc l Γ hi)

theorem globalCatalogue_mem_iff (δ : B.curves.Primitive) :
    δ∈globalCatalogue B hc l Γ hi ↔
      (∃a : ActiveCurveCluster B Γ,∃j : Fin (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.model.boundaries,
        (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.primitiveProjection ((activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary.curve j)=δ) ∨
      ∃i∈isolatedIndices B Γ,Γ i=δ := by
  constructor
  · intro hδ
    obtain ⟨s,hs,he⟩:=Finset.mem_image.mp hδ
    rcases s with s|i
    · exact Or.inl ⟨s.1,s.2,he⟩
    · exact Or.inr ⟨i,by simpa [allSlotIndices] using hs,he⟩
  · rintro (⟨a,j,he⟩|⟨i,hi',he⟩)
    · exact Finset.mem_image.mpr ⟨Sum.inl ⟨a,j⟩,by simp [allSlotIndices],he⟩
    · exact Finset.mem_image.mpr ⟨Sum.inr i,by simp [allSlotIndices,hi'],he⟩

theorem globalCatalogue_simple (hs : ∀i,SimpleTrace B (Γ i))
    (δ : B.curves.Primitive) (hδ : δ∈globalCatalogue B hc l Γ hi) : SimpleTrace B δ := by
  rcases (globalCatalogue_mem_iff B hc l Γ hi δ).mp hδ with ⟨a,j,rfl⟩|⟨i,_,rfl⟩
  · exact (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary_simple j
  · exact hs i

theorem allSlotIndices_card :
    (allSlotIndices B hc l Γ hi).card=
      (∑a : ActiveCurveCluster B Γ,(activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.model.boundaries)+(isolatedIndices B Γ).card := by
  simp only [allSlotIndices,Finset.card_disjSum,Finset.card_univ,Fintype.card_sigma,Fintype.card_fin]

theorem globalCatalogue_card_le (L : ℝ) (hshort : ∀i,B.curves.length (Γ i)≤L) :
    (globalCatalogue B hc l Γ hi).card≤Nat.ceil ((r:ℝ)*L/Real.pi+3*r) := by
  have hc0 : (globalCatalogue B hc l Γ hi).card≤(allSlotIndices B hc l Γ hi).card:=Finset.card_image_le
  rw [allSlotIndices_card B hc l Γ hi] at hc0
  have hiso : (isolatedIndices B Γ).card≤r:=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hs:=active_support_formal_slots_le B hc l Γ hi (originalSupportingPieces B hc l) L hshort
  push_cast at hs
  have hreal : ((globalCatalogue B hc l Γ hi).card:ℝ)≤(r:ℝ)*L/Real.pi+3*r := by
    have hh : ((globalCatalogue B hc l Γ hi).card:ℝ)≤
        ((∑a : ActiveCurveCluster B Γ,(activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.model.boundaries):ℝ)+(isolatedIndices B Γ).card := by
      exact_mod_cast hc0
    have hhiso : ((isolatedIndices B Γ).card:ℝ)≤r:=by exact_mod_cast hiso
    linarith
  exact_mod_cast hreal.trans (Nat.le_ceil _)

theorem formalSide_period_sum :
    (∑s : FormalSide B hc l Γ hi,B.curves.length (formalSideProjection B hc l Γ hi s))=
      ∑a : ActiveCurveCluster B Γ,boundaryLength (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl (fun j _=>(activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.length_preserved ((activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary.curve j))

theorem globalCatalogue_period_sum_le (L : ℝ)
    (hshort : ∀i,B.curves.length (Γ i)≤L) :
    (∑δ∈globalCatalogue B hc l Γ hi,B.curves.length δ)≤3*(r:ℝ)*L := by
  have hs0 : (∑δ∈globalCatalogue B hc l Γ hi,B.curves.length δ)≤
      ∑s∈allSlotIndices B hc l Γ hi,B.curves.length (slotPrimitive B hc l Γ hi s) :=
    Finset.sum_image_le_of_nonneg (fun δ _=>(B.curves.representative δ).period_pos.le)
  have hiso : (∑i∈isolatedIndices B Γ,B.curves.length (Γ i))≤(r:ℝ)*L := by
    calc
      _ ≤ ∑i,B.curves.length (Γ i):=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _=>(B.curves.representative (Γ i)).period_pos.le)
      _ ≤ _ := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hshort i)
  have hper:=active_actual_perimeter_sum_le B hc l Γ hi L hshort
  have hsplit : (∑s∈allSlotIndices B hc l Γ hi,B.curves.length (slotPrimitive B hc l Γ hi s))=
      (∑a : ActiveCurveCluster B Γ,boundaryLength (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary)+
        ∑i∈isolatedIndices B Γ,B.curves.length (Γ i) := by
    rw [allSlotIndices,Finset.sum_disjSum]
    exact congrArg (fun x : ℝ=>x+∑i∈isolatedIndices B Γ,B.curves.length (Γ i))
      (formalSide_period_sum B hc l Γ hi)
  rw [hsplit] at hs0
  linarith

end WP.V5.Stage1.ActualTupleCut
