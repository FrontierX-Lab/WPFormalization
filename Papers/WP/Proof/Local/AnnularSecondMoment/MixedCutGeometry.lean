import Papers.WP.Proof.Local.AnnularSecondMoment.MixedCutSlice
import Papers.WP.Proof.Local.DisjointSourceWindow.Activity

/-! Cutting an actual exterior waist together with the boundary of an
original nonannular carrier preserves that very carrier and its root
fibre. The new physical edge belongs to neither side of the carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.CutSimplicity WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.BoundedCodes
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.DisjointSourceWindow WP.V5.CutSupport
open WP.V5.WindowRecords WP.V5.Stage1.CarrierCut WP.V5.Stage1.ProfileAggregate
open WP.V5.ActualSupportFunctor WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

private theorem exterior_waist_disjoint_from_boundary (Y : CarrierImage B hc SP)
    (γ : B.curves.Primitive) (hOutside : Disjoint (B.curves.trace γ) Y.val)
    (hNew : γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y)) :
    ∀ c ∈ boundaryCatalogue B (normalizedPiece B hc l SP Y),
      Disjoint (B.curves.trace γ) (B.curves.trace c) := by
  intro c hc'
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc'
  apply boundary_disjoint_foreign B hc (normalizedPiece B hc l SP Y)
    (normalizedRegion B hc l SP Y) γ
  · rwa [normalized_image B hc l SP Y]
  · intro he
    apply hNew
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩

/-- In any genuine ordering of the carrier boundary together with a new
exterior simple waist, the original carrier is still the same open
component and the extra edge is the actual annular waist. -/
theorem exterior_waist_realizes_actual_carrier
    (Y : CarrierImage B hc SP) (γ : B.curves.Primitive)
    (hOutside : Disjoint (B.curves.trace γ) Y.val)
    (hNew : γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y))
    {r : ℕ} {W : ℝ} (σ : Window B r W)
    (hCat : windowCatalogue B σ = insert γ (boundaryCatalogue B (normalizedPiece B hc l SP Y))) :
    let D := descriptor B hc l beta σ
    ∃ c : Fin D.components, ∃ e : Fin r,
      σ.val e = γ ∧
      Y.val = (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model ∧
      ¬cutEdgeMeetsCarrier D c e ∧ (∀ f, f ≠ e → cutEdgeMeetsCarrier D c f) := by
  let Q := normalizedPiece B hc l SP Y
  let κ := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  have hCurve (i : Fin r) : sourceCurve B hc l κ i = σ.val i := by
    simp only [κ,sourceCurve,nativeTuple,Equiv.symm_apply_apply]
  have hFront : frontier Y.val = ⋃ j, B.curves.trace (Q.primitiveProjection (Q.boundary.curve j)) := by
    rw [←normalized_image B hc l SP Y]
    exact (normalizedRegion B hc l SP Y).frontier_image
  have hDisj := exterior_waist_disjoint_from_boundary B hc l SP Y γ hOutside hNew
  have hBoundary (j : Fin Q.model.boundaries) :
      Q.primitiveProjection (Q.boundary.curve j) ∈ windowCatalogue B σ := by
    rw [hCat]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have hSub : Y.val ⊆ sourceComplement B hc l κ := by
    intro x hx i hxt
    have hm : σ.val i ∈ insert γ (boundaryCatalogue B Q) := by
      rw [←hCat]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hCurve i] at hxt
    rcases Finset.mem_insert.mp hm with hγ | hcat
    · exact disjoint_left.mp hOutside (hγ ▸ hxt) hx
    · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hcat
      have hh : x ∈ frontier Y.val := by
        rw [hFront]
        exact mem_iUnion.mpr ⟨k,hk.symm ▸ hxt⟩
      have ho : IsOpen Y.val := by rw [←normalized_image B hc l SP Y]; exact Q.image_open
      have hF : Disjoint Y.val (frontier Y.val) := by
        simpa only [ho.interior_eq] using (disjoint_interior_frontier (s:=Y.val))
      exact disjoint_left.mp hF hx hh
  have hFS : frontier Y.val ⊆ ⋃ i,B.curves.trace (sourceCurve B hc l κ i) := by
    intro x hx
    rw [hFront] at hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp (hBoundary k)
    exact mem_iUnion.mpr ⟨i,by rwa [hCurve i,hi']⟩
  obtain ⟨c,hcY,_hUnique⟩ := exists_unique_piece_of_frontier B hc l κ hi hs hd beta Y.val
    (by rw [←normalized_image B hc l SP Y]; exact Q.image_open)
    (by rw [←normalized_image B hc l SP Y]; exact Q.image_connected)
    (by rw [←normalized_image B hc l SP Y]; exact normalized_nonempty B hc l SP Y) hSub hFS
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp (show γ ∈ windowCatalogue B σ by rw [hCat]; simp)
  refine ⟨c,e,he,hcY,?_ ,?_⟩
  · rintro ⟨b,hb⟩
    let J := halfSideEquiv B hc l κ hi hs hd beta c
    let w := J.symm ⟨(e,b),hb⟩
    have hw : (J w).val.1 = e :=
      congrArg (fun s => s.val.1) (J.apply_symm_apply ⟨(e,b),hb⟩)
    let x := B.surface.project ((B.curves.representative γ).axis 0)
    have hx : x ∈ B.curves.trace γ := ⟨_,⟨0,rfl⟩,rfl⟩
    have hxF : x ∈ frontier Y.val := by
      rw [hcY,(pieceAt_region B hc l κ hi hs hd beta c).frontier_image]
      apply mem_iUnion.mpr
      refine ⟨w,?_⟩
      rw [boundary_eq B hc l κ hi hs hd beta c w]
      change x ∈ B.curves.trace (sourceCurve B hc l κ (J w).val.1)
      rwa [hw,hCurve e,he]
    rw [hFront] at hxF
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hxF
    have hm : Q.primitiveProjection (Q.boundary.curve i) ∈ boundaryCatalogue B Q :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact disjoint_left.mp (hDisj _ hm) hx hi'
  · intro i hne
    have hm : σ.val i ∈ insert γ (boundaryCatalogue B Q) := by
      rw [← hCat]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hmem := (Finset.mem_insert.mp hm).resolve_left
      (fun hh => hne (σ.property.1 (hh.trans he.symm)))
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hmem
    exact actual_child_incident_at_original_boundary B hc l beta κ hi hs hd Q
      (normalizedRegion B hc l SP Y) c ((normalized_image B hc l SP Y).trans hcY) j i
      (hj.trans (hCurve i).symm)

/-- Every original nonzero nonannular fibre paired with a new exterior
simple waist has an actual bounded ordered window readout, preserving
the physical carrier set, the waist label and the full original fibre. -/
theorem nonzero_exterior_waist_has_bounded_window
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (Y : CarrierImage B hc SP) (γ : B.curves.Primitive) (hγ : SimpleTrace B γ)
    (hLen : B.curves.length γ ≤ L)
    (hOutside : Disjoint (B.curves.trace γ) Y.val)
    (hNew : γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y))
    (hNZ : physicalCarrierFibre B hc h SP R j f Y ≠ 0) :
    let M := WP.V5.NativeRootBudget.rootCap R j
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    ∃ r ≤ M+3, ∃ σ : Window B r W,
      ∃ c : Fin (descriptor B hc l beta σ).components, ∃ e : Fin r,
      windowCatalogue B σ = insert γ (boundaryCatalogue B (normalizedPiece B hc l SP Y)) ∧
      σ.val e = γ ∧
      Y.val = (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model ∧
      let D := descriptor B hc l beta σ
      2*D.genus c+D.boundaryCount c ≤ M+2 ∧
      ¬cutEdgeMeetsCarrier D c e ∧ (∀ i, i ≠ e → cutEdgeMeetsCarrier D c i) ∧
      actualFibre R j f (actualComponentCoreGroup B hc h l
        (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
        (nativeTuple_disjoint B hc l σ) beta c) = physicalCarrierFibre B hc h SP R j f Y := by
  intro M W
  let Q := normalizedPiece B hc l SP Y
  let F := insert γ (boundaryCatalogue B Q)
  have hBound := physical_carrier_catalogue_short_of_nonzero B hc h l beta SP R hR j f hf Y hNZ
  have hShort : F ⊆ B.curves.short W := by
    intro c hc'
    apply (B.curves.mem_short _ _).mpr
    rcases Finset.mem_insert.mp hc' with hEq | hOld
    · exact (hEq ▸ hLen).trans (le_max_right _ _)
    · exact ((B.curves.mem_short _ _).mp (hBound hOld)).trans (le_max_left _ _)
  have hSimple : ∀ c∈F,SimpleTrace B c := by
    intro c hc'
    rcases Finset.mem_insert.mp hc' with hEq | hOld
    · exact hEq ▸ hγ
    · exact boundaryCatalogue_simple B Q c hOld
  have hD := exterior_waist_disjoint_from_boundary B hc l SP Y γ hOutside hNew
  have hDisjoint : ∀ c∈F,∀ d∈F,c≠d → Disjoint (B.curves.trace c) (B.curves.trace d) := by
    intro c hcF d hdF hne
    rcases Finset.mem_insert.mp hcF with heq | hcOld
    · subst c
      exact hD d ((Finset.mem_insert.mp hdF).resolve_left hne.symm)
    · rcases Finset.mem_insert.mp hdF with heq | hdOld
      · subst d
        exact (hD c hcOld).symm
      · exact boundaryCatalogue_disjoint B Q (normalizedBoundary B hc l SP Y) c d hcOld hdOld hne
  let F' : ShortCatalogue B W := ⟨F,hShort,hSimple,hDisjoint⟩
  let r := Fintype.card (↥F)
  let σ : Window B r W := catalogueWindow B F' (Fintype.equivFin ↥F).symm
  have hF : windowCatalogue B σ = F := catalogueWindow_catalogue B F' _
  obtain ⟨c,e,he,hY,hE,hC⟩ := exterior_waist_realizes_actual_carrier B hc l beta SP Y γ hOutside hNew σ hF
  let D := descriptor B hc l beta σ
  let κ := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  have hFibre := CommonCutFibres.actual_child_fibre_eq_original_physical B hc h l beta κ hi hs hd
    SP Y c hY R j f hf
  have hActive : actualFibre R j f (actualComponentCoreGroup B hc h l κ hi hs hd beta c) ≠ 0 :=
    fun hzero => hNZ (by simpa only [hFibre] using hzero)
  have hCap : 2*D.genus c+D.boundaryCount c ≤ M+2 :=
    WP.V5.NativeRootBudget.nonzero_component_type_bound B hc h l κ hi hs hd beta c R hR j f hf hActive
  have hext : D.edgeVertex (e,0) ∉ ({c} : Finset (Fin D.components)) ∧
      D.edgeVertex (e,1) ∉ ({c} : Finset (Fin D.components)) := by
    constructor
    · intro hp
      exact hE ⟨0,Finset.mem_singleton.mp hp⟩
    · intro hp
      exact hE ⟨1,Finset.mem_singleton.mp hp⟩
  have hCover (i : Fin r) (hie : i ≠ e) :
      D.edgeVertex (i,0) ∈ ({c} : Finset (Fin D.components)) ∨
        D.edgeVertex (i,1) ∈ ({c} : Finset (Fin D.components)) := by
    obtain ⟨b,hb⟩ := hC i hie
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  have hRank := carrierSlots_add_one_eq_rank_add_internal D {c} e hext hCover
  rw [carrierSlots_eq_sum,Finset.sum_singleton] at hRank
  have hBoundary := CutGraphData.boundaryCount_eq D c
  have hDegree : CutGraphData.degree D c = slotCount D c := by
    simp only [CutGraphData.degree,slotCount,Fintype.card_subtype]
  rw [hDegree] at hBoundary
  have hRk : r ≤ M+3 := by omega
  exact ⟨r,hRk,σ,c,e,hF,he,hY,hCap,hE,hC,hFibre⟩

end WP.V5.Stage1.MixedCarrierWaist
