import Papers.WP.Proof.Geometry.ActualFiniteCutCompactCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsEnds
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

/-- Zero ACTUAL cusp classes make the WHOLE closed native model compact,
by the proved finite compact-core/true-tail exhaustion. The open interior
is never substituted for this space. -/
theorem finite_cut_whole_compact_of_no_cusps
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀ d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (hzero : Nat.card (ParabolicCuspClass (pieceGroup Delta F z))=0) :
    IsCompact (univ : Set (finiteCutQuotientSurface Delta hf F hs hd z hz).Point) := by
  obtain ⟨hCompact,hFinite,hCover⟩ := finiteCutCompactCore_finite_tail_exhaustion Delta F z hz hf hs hd
  let _ := hFinite
  let _ : IsEmpty (ParabolicCuspClass (pieceGroup Delta F z)) := ⟨fun c=>by
    let _ : Nonempty (ParabolicCuspClass (pieceGroup Delta F z)) := ⟨c⟩
    have hp := Nat.card_pos (α:=ParabolicCuspClass (pieceGroup Delta F z))
    omega⟩
  have hSub : (univ : Set (finiteCutQuotientSurface Delta hf F hs hd z hz).Point) ⊆
      finiteCutCompactCore Delta F z hz := by
    intro p _
    have hp := hCover.subset (mem_univ p)
    rcases hp with hp|hp
    · exact hp
    · obtain ⟨c,_hc⟩ := mem_iUnion.mp hp
      exact isEmptyElim c
  exact hCompact.of_isClosed_subset isClosed_univ hSub


end WP.V5.Stage1.NativePantsEnds
