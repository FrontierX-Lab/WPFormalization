import Papers.WP.Proof.Local.AnnularSecondMoment.MixedPhysicalWindow
import Papers.WP.Proof.Local.GlobalPairWindows.WindowFactorial

/-! The marked exterior leading designation is independent of the
ordering of the genuine physical union cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000

universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.WindowRecords
open WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.RootedProfile WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1.NonzeroCommonCut WP.V5.Stage1.ActualBoundaryGraph
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Genuine exterior marked leading cut: one true nonannular root and
one edge not incident to it, with the original complexity and degree test. -/
def MixedLeadingEligible {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (v : Fin D.components) (e : Fin r) : Prop :=
  2*D.genus v+D.boundaryCount v ≤ M+2 ∧
    ¬cutEdgeMeetsCarrier D v e ∧ (∀ f, f ≠ e → cutEdgeMeetsCarrier D v f) ∧
    cutAllocationLeadingWithOffset D {v} 0

theorem mixedLeadingEligible_isomorphism {n r : ℕ} {D E : MulticurveCutData n r}
    (a : D.Isomorphism E) (M : ℕ) (v : Fin D.components) (e : Fin r) :
    MixedLeadingEligible D M v e ↔ MixedLeadingEligible E M (a.vertexEquiv v) e := by
  have hcap : 2*D.genus v+D.boundaryCount v ≤ M+2 ↔
      2*E.genus (a.vertexEquiv v)+E.boundaryCount (a.vertexEquiv v) ≤ M+2 := by
    rw [a.genus_eq,←a.boundaryCount_eq]
  have hInc (f : Fin r) : cutEdgeMeetsCarrier D v f ↔ cutEdgeMeetsCarrier E (a.vertexEquiv v) f := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨if a.flip f then i.rev else i,(a.edge_eq f i).symm.trans (congrArg a.vertexEquiv hi)⟩
    · rintro ⟨i,hi⟩
      have h := (a.symm.edge_eq f i).symm.trans (congrArg a.vertexEquiv.symm hi)
      exact ⟨if a.symm.flip f then i.rev else i,by simpa only [Equiv.symm_apply_apply] using h⟩
  have hLead : cutAllocationLeadingWithOffset D {v} 0 ↔
      cutAllocationLeadingWithOffset E {a.vertexEquiv v} 0 := by
    simpa only [Finset.map_singleton,Equiv.toEmbedding_apply] using
      cutAllocationLeadingWithOffset_isomorphism a {v} 0
  unfold MixedLeadingEligible
  exact and_congr hcap (and_congr (not_congr (hInc e)) (and_congr
    (forall_congr' (fun f => imp_congr_right (fun _ => hInc f))) hLead))

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)

private theorem window_child_image_injective {r : ℕ} {W : ℝ} (σ : Window B r W) :
    Function.Injective (fun c : Fin (descriptor B hc l beta σ).components =>
      (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model) :=
  WP.V5.Stage1.PhysicalPairCut.childImage_injective B hc l beta (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)

theorem window_marked_internal_count {r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (e : Fin r)
    (he : ¬cutEdgeMeetsCarrier D c e) (hc : ∀ i, i ≠ e → cutEdgeMeetsCarrier D c i) :
    slotCount D c + 1 = r + (D.internalEdges {c}).card := by
  have hOff : D.edgeVertex (e,0) ∉ ({c} : Finset (Fin D.components)) ∧
      D.edgeVertex (e,1) ∉ ({c} : Finset (Fin D.components)) := by
    constructor
    · intro h
      exact he ⟨0,Finset.mem_singleton.mp h⟩
    · intro h
      exact he ⟨1,Finset.mem_singleton.mp h⟩
  have hCover (i : Fin r) (hi : i ≠ e) :
      D.edgeVertex (i,0) ∈ ({c} : Finset (Fin D.components)) ∨
        D.edgeVertex (i,1) ∈ ({c} : Finset (Fin D.components)) := by
    obtain ⟨b,hb⟩ := hc i hi
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  simpa only [carrierSlots_eq_sum,Finset.sum_singleton] using
    carrierSlots_add_one_eq_rank_add_internal D {c} e hOff hCover

variable (SP : SupportingPieceClassics B hc)

/-- Every physical enumeration of the SAME exterior waist and original
carrier has the SAME leading designation for its unique root. -/
theorem mixed_physical_leading_iff_in_window
    {r : ℕ} {W : ℝ} (Y : CarrierImage B hc SP) (γ : B.curves.Primitive)
    (hOut : Disjoint (B.curves.trace γ) Y.val)
    (hNew : γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y))
    (σ : Window B r W)
    (hCat : windowCatalogue B σ = insert γ (boundaryCatalogue B (normalizedPiece B hc l SP Y)))
    (c : Fin (descriptor B hc l beta σ).components)
    (hY : Y.val = (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model) :
    isLeadingPhysicalExteriorPair B hc l beta SP W Y γ ↔
      cutAllocationLeadingWithOffset (descriptor B hc l beta σ) {c} 0 := by
  refine ⟨?_,fun h => ⟨r,σ,c,hCat,hY,h⟩⟩
  rintro ⟨s,τ,d,hCatτ,hYτ,hLead⟩
  let D := descriptor B hc l beta τ
  let E := descriptor B hc l beta σ
  have hEqual := hCatτ.trans hCat.symm
  have hRank : s = r := (windowCatalogue_card B τ).symm.trans (congrArg Finset.card hEqual)
    |>.trans (windowCatalogue_card B σ)
  have hCut : MarkedCut.orderedCut l.group (nativeTuple B hc l τ) =
      MarkedCut.orderedCut l.group (nativeTuple B hc l σ) := by
    rw [window_native_cut,window_native_cut,hEqual]
  let e : Fin D.components ≃ Fin E.components := rootEquiv B hc l beta
    (nativeTuple B hc l τ) (nativeTuple_injective B hc l τ) (nativeTuple_simple B hc l τ) (nativeTuple_disjoint B hc l τ)
    (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
    hCut
  have hPiece (v : Fin D.components) : piece B hc l beta τ v = piece B hc l beta σ (e v) :=
    pieceAt_rootEquiv B hc l beta
      (nativeTuple B hc l τ) (nativeTuple_injective B hc l τ) (nativeTuple_simple B hc l τ) (nativeTuple_disjoint B hc l τ)
      (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
      hCut v
  have hd : e d = c := by
    apply window_child_image_injective B hc l beta σ
    change (piece B hc l beta σ (e d)).point '' intrinsicInterior (piece B hc l beta σ (e d)).model =
      (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model
    rw [←hPiece d,←hYτ,hY]
  have hg (v : Fin D.components) : D.genus v = E.genus (e v) :=
    (genus_rootEquiv B hc l beta
      (nativeTuple B hc l τ) (nativeTuple_injective B hc l τ) (nativeTuple_simple B hc l τ) (nativeTuple_disjoint B hc l τ)
      (nativeTuple B hc l σ) (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
      hCut v).symm
  have hSlots {k : ℕ} (ω : Window B k W) (v : Fin (descriptor B hc l beta ω).components) :
      slotCount (descriptor B hc l beta ω) v = (piece B hc l beta ω v).model.boundaries := by
    have he := Fintype.card_congr (halfSideEquiv B hc l (nativeTuple B hc l ω)
      (nativeTuple_injective B hc l ω) (nativeTuple_simple B hc l ω) (nativeTuple_disjoint B hc l ω) beta v)
    change slotCount (cutData B hc l (nativeTuple B hc l ω)
      (nativeTuple_injective B hc l ω) (nativeTuple_simple B hc l ω) (nativeTuple_disjoint B hc l ω) beta) v =
      (pieceAt B hc l (nativeTuple B hc l ω) (nativeTuple_injective B hc l ω)
        (nativeTuple_simple B hc l ω) (nativeTuple_disjoint B hc l ω) beta v).model.boundaries
    simpa only [slotCount,Fintype.card_subtype,Fintype.card_fin] using he.symm
  have hs (v : Fin D.components) : slotCount D v = slotCount E (e v) :=
    (hSlots τ v).trans ((congrArg (fun P : IntrinsicPiece B => P.model.boundaries) (hPiece v)).trans
      (hSlots σ (e v)).symm)
  obtain ⟨d',a,_ha,hYd',hOffτ,hCoverτ⟩ := exterior_waist_realizes_actual_carrier B hc l beta SP Y γ hOut
    hNew τ hCatτ
  obtain ⟨c',b,_hb,hYc',hOffσ,hCoverσ⟩ := exterior_waist_realizes_actual_carrier B hc l beta SP Y γ hOut
    hNew σ hCat
  have hd' : d' = d := window_child_image_injective B hc l beta τ (hYd'.symm.trans hYτ)
  have hc' : c' = c := window_child_image_injective B hc l beta σ (hYc'.symm.trans hY)
  subst d'
  subst c'
  have hIτ := window_marked_internal_count D d a hOffτ hCoverτ
  have hIσ := window_marked_internal_count E c b hOffσ hCoverσ
  have hs' := hs d
  rw [hd] at hs'
  have hInt : (D.internalEdges {d}).card = (E.internalEdges (({d} : Finset _).map e.toEmbedding)).card := by
    rw [Finset.map_singleton,Equiv.toEmbedding_apply,hd]
    omega
  have he := (cutAllocationLeadingWithOffset_transport e hg hs {d} 0 hInt).mp hLead
  simpa only [Finset.map_singleton,Equiv.toEmbedding_apply,hd] using he

/-- Every ordering over one active physical pair gives exactly one
eligible leading root and marked edge with both original fibre factors. -/
theorem leading_physical_pair_window_exact
    (h : DeckRegularity B.surface) (R : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    {r : ℕ} {W : ℝ} (Y : CarrierImage B hc SP) (γ : B.curves.Primitive)
    (hOut : Disjoint (B.curves.trace γ) Y.val)
    (hNew : γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y))
    (hLead : isLeadingPhysicalExteriorPair B hc l beta SP W Y γ)
    (hActive : physicalCarrierFibre B hc h SP R j f Y ≠ 0)
    (σ : Window B r W)
    (hCat : windowCatalogue B σ = insert γ (boundaryCatalogue B (normalizedPiece B hc l SP Y))) :
    ∃! p : Fin (descriptor B hc l beta σ).components × Fin r,
      σ.val p.2 = γ ∧
      Y.val = (piece B hc l beta σ p.1).point '' intrinsicInterior (piece B hc l beta σ p.1).model ∧
      MixedLeadingEligible (descriptor B hc l beta σ) (rootCap R j) p.1 p.2 ∧
      actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l σ)
        (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ) beta
        p.1) = physicalCarrierFibre B hc h SP R j f Y := by
  obtain ⟨c,e,he,hY,hOff,hCover⟩ := exterior_waist_realizes_actual_carrier B hc l beta SP Y γ
    hOut hNew σ hCat
  let κ := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  have hF := WP.V5.Stage1.CommonCutFibres.actual_child_fibre_eq_original_physical
    B hc h l beta κ hi hs hd SP Y c hY R j f hf
  have hBudget : 2*(descriptor B hc l beta σ).genus c+(descriptor B hc l beta σ).boundaryCount c ≤ rootCap R j+2 :=
    nonzero_component_type_bound B hc h l κ hi hs hd beta c R hR j f hf
      (by rwa [hF])
  have hLead' := (mixed_physical_leading_iff_in_window B hc l beta SP Y γ hOut hNew σ hCat c hY).mp hLead
  refine ⟨(c,e),⟨he,hY,⟨hBudget,hOff,hCover,hLead'⟩,hF⟩,?_⟩
  rintro ⟨d,b⟩ ⟨hb,hd,_,_⟩
  exact Prod.ext (window_child_image_injective B hc l beta σ (hd.symm.trans hY))
    (σ.property.1 (hb.trans he.symm))

/-- The marked edge and the boundary of its one actual carrier form
exactly the ordered cut's physical catalogue. -/
theorem mixed_window_catalogue_eq_boundary_insert
    {r : ℕ} {W : ℝ} (σ : Window B r W)
    (c : Fin (descriptor B hc l beta σ).components) (e : Fin r)
    (hCover : ∀ i, i ≠ e → cutEdgeMeetsCarrier (descriptor B hc l beta σ) c i) :
    windowCatalogue B σ = insert (σ.val e) (boundaryCatalogue B (piece B hc l beta σ c)) := by
  let κ := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  have hCurve (i : Fin r) : sourceCurve B hc l κ i = σ.val i := by
    simp only [κ,sourceCurve,nativeTuple,Equiv.symm_apply_apply]
  have hInc (i : Fin r) :
      σ.val i ∈ boundaryCatalogue B (piece B hc l beta σ c) ↔
        cutEdgeMeetsCarrier (descriptor B hc l beta σ) c i := by
    have h := sourceCurve_mem_child_catalogue_iff B hc l beta κ hi hs hd c i
    rw [hCurve i] at h
    exact h
  ext γ
  constructor
  · intro hγ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hγ
    by_cases h : i = e
    · exact Finset.mem_insert.mpr (Or.inl (congrArg σ.val h))
    · exact Finset.mem_insert.mpr (Or.inr ((hInc i).mpr (hCover i h)))
  · intro hγ
    rcases Finset.mem_insert.mp hγ with hγ | hγ
    · exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,hγ.symm⟩
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hγ
      let p := halfSideEquiv B hc l κ hi hs hd beta c a
      have he := boundary_eq B hc l κ hi hs hd beta c a
      rw [hCurve] at he
      exact Finset.mem_image.mpr ⟨p.val.1,Finset.mem_univ _,he.symm⟩

/-- Every contributing eligible window gives back the same original
physical nonannular carrier and the same short separating waist. -/
theorem active_leading_window_has_physical_pair
    (h : DeckRegularity B.surface) (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    {r : ℕ} {W : ℝ} (σ : Window B r W)
    (c : Fin (descriptor B hc l beta σ).components) (e : Fin r)
    (hLead : MixedLeadingEligible (descriptor B hc l beta σ) (rootCap R j) c e)
    (hLen : B.curves.length (σ.val e) ≤ L)
    (hActive : actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l σ)
      (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
      (nativeTuple_disjoint B hc l σ) beta c) ≠ 0) :
    ∃ Y : CarrierImage B hc SP,
      Y.val = (piece B hc l beta σ c).point '' intrinsicInterior (piece B hc l beta σ c).model ∧
      SimpleTrace B (σ.val e) ∧ B.curves.length (σ.val e) ≤ L ∧
      Disjoint (B.curves.trace (σ.val e)) Y.val ∧
      (σ.val e) ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y) ∧
      windowCatalogue B σ = insert (σ.val e) (boundaryCatalogue B (normalizedPiece B hc l SP Y)) ∧
      isLeadingPhysicalExteriorPair B hc l beta SP W Y (σ.val e) ∧
      physicalCarrierFibre B hc h SP R j f Y =
        actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l σ)
          (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
          (nativeTuple_disjoint B hc l σ) beta c) := by
  let κ := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  let Q := pieceAt B hc l κ hi hs hd beta c
  obtain ⟨Y,hY,hF,_⟩ := nonzero_actual_child_original_physical
    B hc h l beta κ hi hs hd SP c R j f hf hActive
  have hCatY : boundaryCatalogue B (normalizedPiece B hc l SP Y) = boundaryCatalogue B Q :=
    normalized_catalogue B hc l SP Y Q (pieceAt_region B hc l κ hi hs hd beta c)
      (pieceAt_boundaryData B hc l κ hi hs hd beta c) hY.symm
  have hCurve (i : Fin r) : sourceCurve B hc l κ i = σ.val i := by
    simp only [κ,sourceCurve,nativeTuple,Equiv.symm_apply_apply]
  have hOutside : Disjoint (B.curves.trace (σ.val e)) Y.val := by
    apply Set.disjoint_left.mpr
    intro x hx hxY
    rw [hY,pieceAt_image] at hxY
    exact hxY.1 e (by rwa [hCurve])
  have hNew : (σ.val e) ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y) := by
    rw [hCatY,←hCurve]
    exact (sourceCurve_mem_child_catalogue_iff B hc l beta κ hi hs hd c e).not.mpr hLead.2.1
  have hCat : windowCatalogue B σ = insert (σ.val e) (boundaryCatalogue B (normalizedPiece B hc l SP Y)) := by
    rw [hCatY]
    exact mixed_window_catalogue_eq_boundary_insert B hc l beta σ c e hLead.2.2.1
  exact ⟨Y,hY,σ.property.2.1 e,hLen,hOutside,hNew,hCat,⟨r,σ,c,hCat,hY,hLead.2.2.2⟩,hF⟩

end WP.V5.Stage1.MixedCarrierWaist
