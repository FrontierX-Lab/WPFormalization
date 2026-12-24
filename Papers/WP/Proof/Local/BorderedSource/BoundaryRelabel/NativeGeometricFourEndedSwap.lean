import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedMovedShoreEnds
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeReplacementCoarseGluing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeShoreSlotTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShoreNewNativePartition
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourExteriorSlotSwap

/-! Realize the specified native four-ended change by genuine simple geodesics,
the complete ambient complement comparison, and a common physical lift. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "W" e:max => componentImage Δ K ((η).symm (parent ((D).edgeVertex (e,0))))
local notation "Q" e:max => nativeMarkedShoreSlotEquiv Δ κ hi hs hd hf β e

/-- Three common peripheral factors use the two genuine physical periods
and the four actual adjacent based domains after replacement. -/
structure NativeFourEndedSwapWords
    (κ' : Fin r → Classes.Primitive Δ) (e : Fin r) where
  X : Δ
  Y : Δ
  Z : Δ
  γ : Δ
  U : ℍ
  V : ℍ
  U' : ℍ
  V' : ℍ
  oldPeriod : X*Y = ((deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck)⁻¹
  newPeriod : Y*Z = γ*((deckEquiv Δ).symm (Classes.representative Δ (κ' e)).deck)⁻¹*γ⁻¹
  oldU : U ∈ cutOpen Δ F
  oldV : V ∈ cutOpen Δ F
  oldFrontierU : axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U)
  oldFrontierV : axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V)
  oldOpposite : cutComponent Δ F U ≠ cutComponent Δ F V
  oldY : Y ∈ pieceStabilizer Δ F U
  oldZ : Z ∈ pieceStabilizer Δ F V
  oldYReduced : Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck)
  oldZReduced : Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck)
  newU : U' ∈ cutOpen Δ (orderedCut Δ κ')
  newV : V' ∈ cutOpen Δ (orderedCut Δ κ')
  newFrontierU : axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ (orderedCut Δ κ') U')
  newFrontierV : axisLift Δ (κ' e) 1 ⊆ frontier (pieceDomain Δ (orderedCut Δ κ') V')
  newOpposite : cutComponent Δ (orderedCut Δ κ') U' ≠ cutComponent Δ (orderedCut Δ κ') V'
  newX : γ⁻¹*X*γ ∈ pieceStabilizer Δ (orderedCut Δ κ') U'
  newY : γ⁻¹*Y*γ ∈ pieceStabilizer Δ (orderedCut Δ κ') V'
  newXReduced : γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ' e)).deck)
  newYReduced : γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ' e)).deck)
  commonLift : (axisLift Δ (κ e) 1 ∩ axisLift Δ (κ' e) γ).Nonempty

/-- The actual native single waist replacement and its original labelled
incidence, together with the physical period witnesses. -/
structure NativeGeometricFourEndedSwap (e : Fin r) (p q : Slot n r) where
  classes : Fin r → Classes.Primitive Δ
  injective : Injective classes
  simple : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (classes i)).axis)
    (Ico 0 (Classes.length Δ (classes i)))
  disjoint : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (classes i)) (Classes.trace Δ (classes j))
  keep : classes ∘ ι = κ ∘ ι
  changed : classes e ≠ κ e
  oldInside : Classes.trace Δ (κ e) ⊆ W e
  newInside : Classes.trace Δ (classes e) ⊆ W e
  complementComparison : ↥(complement Δ F) ≃ₜ ↥(complement Δ (orderedCut Δ classes))
  words : NativeFourEndedSwapWords Δ κ classes e
  reverseWaist : Bool
  vertexEquiv : Fin (D).components ≃ Fin (cutData Δ classes injective simple disjoint hf β).components
  incidence : ∀ x, vertexEquiv (multicurveIncidence D (Equiv.swap p q x)) =
    reorientPantsIncidence (multicurveIncidence (cutData Δ classes injective simple disjoint hf β))
      (fun j => if j = e then reverseWaist else false) x

/-- A specified pair of exterior slots on different original pants is
swapped by the actual native simple replacement with its exact physical words. -/
theorem nonempty_original_native_geometric_four_ended_swap
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (D).edgeVertex (e,0) ≠ (D).edgeVertex (e,1))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3)
    (p q : Slot n r) (hp : ∀ j : Fin 2, p ≠ .inr (e,j))
    (hq : ∀ j : Fin 2, q ≠ .inr (e,j))
    (hP : multicurveIncidence D p = (D).edgeVertex (e,0))
    (hQ : multicurveIncidence D q = (D).edgeVertex (e,1)) :
    Nonempty (NativeGeometricFourEndedSwap Δ κ hi hs hd hf β ι e p q) := by
  classical
  let m₀ := (Q (e,0)).symm ⟨p,hP⟩
  let m₁ := (Q (e,1)).symm ⟨q,hQ⟩
  have hm₀ : ((Q (e,0)) m₀).val = p :=
    congrArg Subtype.val ((Q (e,0)).apply_symm_apply _)
  have hm₁ : ((Q (e,1)) m₁).val = q :=
    congrArg Subtype.val ((Q (e,1)).apply_symm_apply _)
  have hx₀ : m₀ ≠ Sum.inl ((markedSideEquiv Δ κ hi hs hd).symm (e,0)).2 := by
    intro h
    exact hp 0 (hm₀.symm.trans ((congrArg (fun a => ((Q (e,0)) a).val) h).trans
      (nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,0))))
  have hx₁ : m₁ ≠ Sum.inl ((markedSideEquiv Δ κ hi hs hd).symm (e,1)).2 := by
    intro h
    exact hq 1 (hm₁.symm.trans ((congrArg (fun a => ((Q (e,1)) a).val) h).trans
      (nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,1))))
  obtain ⟨E₀,k₀,hk₀,hk₀',hAll₀,hE₀,hR₀⟩ :=
    actual_pants_shore_chart_with_prescribed_moved_end Δ κ hi hs hd hf β ι e hOmit hNe hPants 0 m₀ hx₀
  obtain ⟨E₁,k₁,hk₁,hk₁',hAll₁,hE₁,hR₁⟩ :=
    actual_pants_shore_chart_with_prescribed_moved_end Δ κ hi hs hd hf β ι e hOmit hNe hPants 1 m₁ hx₁
  obtain ⟨A,J₀,J₁,hSeam,hI₀,hI₁,hO₀,hO₁,hS₀,hS₁⟩ :=
    actual_ordered_cuff_normalized_seam_chart_from_shores Δ κ hi hs hd hf β ι e hOmit hNe E₀ E₁ hE₀ hE₁
  obtain ⟨κ',hi',hs',hd',hKeep,hChanged,hNe',⟨M,hM⟩,X,Y,Z,γ,U,V,U',V',
    hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,hU',hV',hUF',hVF',hUV',hX',hY',hXnc',hYnc',hMeet⟩ :=
    actual_ordered_replacement_shared_words_with_common_lift Δ κ hi hs hd hf β ι e hOmit hNe A hSeam
  obtain ⟨hNew,hParts,⟨Hcomp⟩⟩ := original_native_replacement_geometry_of_common_lift Δ κ hi hs hd hf β ι
    e hOmit κ' hi' hs' hd' hKeep γ hMeet M
  let F' := orderedCut Δ κ'
  let D' := cutData Δ κ' hi' hs' hd' hf β
  let α' := componentEquiv Δ κ' hi' hs' hd' hf β
  have hTrace (x : W e) : x.val ∈ Classes.trace Δ (κ' e) ↔
      ‖M.newFrame.symm (unitFourPuncturePlaneHomeomorph (A x)).val‖ = 1 := by
    have hx : x.val ∈ Classes.trace Δ (κ' e) ↔
        (M.plane x).val ∈ (Subtype.val ∘ M.plane) '' (Subtype.val ⁻¹' Classes.trace Δ (κ' e)) :=
      ⟨fun h => ⟨x,h,rfl⟩,by
        rintro ⟨y,hy,he⟩
        have hxy : y = x := M.plane.injective (Subtype.ext he)
        exact hxy ▸ hy⟩
    rw [M.newTrace,hM] at hx
    rw [hx]
    change _ ∈ M.newFrame '' Metric.sphere 0 1 ↔ _
    rw [M.newFrame.image_eq_preimage_symm]
    simp only [mem_preimage,Metric.mem_sphere,Complex.dist_eq,sub_zero,Homeomorph.trans_apply]
  obtain ⟨v₀,v₁,hSides,hK₀,hM₀,hK₁,hM₁⟩ :=
    actual_chosen_four_ended_partition_reads_new_end_vertices Δ κ hi hs hd hf β ι e A E₀ E₁ J₀ J₁ M.newFrame
      k₀ m₀ k₁ m₁ hR₀ hR₁ hI₀ hI₁ hO₀ hO₁ hS₀ hS₁ M.newInsideZero M.newInsideOne M.newOutsideMinusOne
      F' (orderedCut_simple Δ κ' hs') (orderedCut_disjoint Δ κ' hd') (Classes.trace Δ (κ' e)) hTrace
      (α'.symm (D'.edgeVertex (e,0))) (α'.symm (D'.edgeVertex (e,1))) (α'.symm.injective.ne hNe') hParts
  have hOld : Classes.trace Δ (κ e) ⊆ W e := by
    rw [native_ordered_single_cuff_chamber_decomposition Δ κ hi hs hd hf β ι e hOmit]
    exact subset_union_right
  let v := (η).symm (parent ((D).edgeVertex (e,0)))
  obtain ⟨G,hGflip,hG⟩ := original_native_replacement_gluing_to_fixed_coarse Δ κ hi hs hd hf β ι
    (κ ∘ ι) (hi.comp ι.injective) (fun j => hs (ι j)) (fun j l h => hd (ι j) (ι l) (ι.injective.ne h))
    rfl e hOmit v hOld
  obtain ⟨G',hG'flip,hG'⟩ := original_native_replacement_gluing_to_fixed_coarse Δ κ' hi' hs' hd' hf β ι
    (κ ∘ ι) (hi.comp ι.injective) (fun j => hs (ι j)) (fun j l h => hd (ι j) (ι l) (ι.injective.ne h))
    hKeep.symm e hOmit v hNew
  let a := ((Q (e,0)) k₀).val
  let b := ((Q (e,1)) k₁).val
  have hA : multicurveIncidence D a = (D).edgeVertex (e,0) := ((Q (e,0)) k₀).property
  have hB : multicurveIncidence D b = (D).edgeVertex (e,1) := ((Q (e,1)) k₁).property
  have ha : a ≠ p := fun h => hk₀ ((Q (e,0)).injective (Subtype.ext (h.trans hm₀.symm)))
  have hb : b ≠ q := fun h => hk₁ ((Q (e,1)).injective (Subtype.ext (h.trans hm₁.symm)))
  have hAllA (x : Slot n r) (hx : multicurveIncidence D x = (D).edgeVertex (e,0)) :
      x = .inr (e,0) ∨ x = p ∨ x = a := by
    obtain ⟨m,hm⟩ := (Q (e,0)).surjective ⟨x,hx⟩
    have hval : ((Q (e,0)) m).val = x := congrArg Subtype.val hm
    rcases hAll₀ m with h | h | h
    · exact Or.inl (hval.symm.trans (h.symm ▸ nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,0)))
    · exact Or.inr (Or.inl (hval.symm.trans (h.symm ▸ hm₀)))
    · exact Or.inr (Or.inr (hval.symm.trans (h.symm ▸ rfl)))
  have hAllB (x : Slot n r) (hx : multicurveIncidence D x = (D).edgeVertex (e,1)) :
      x = .inr (e,1) ∨ x = q ∨ x = b := by
    obtain ⟨m,hm⟩ := (Q (e,1)).surjective ⟨x,hx⟩
    have hval : ((Q (e,1)) m).val = x := congrArg Subtype.val hm
    rcases hAll₁ m with h | h | h
    · exact Or.inl (hval.symm.trans (h.symm ▸ nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,1)))
    · exact Or.inr (Or.inl (hval.symm.trans (h.symm ▸ hm₁)))
    · exact Or.inr (Or.inr (hval.symm.trans (h.symm ▸ rfl)))
  have hKeepAt (j : Fin r) (hj : j ≠ e) : κ' j = κ j := by
    obtain ⟨c,rfl⟩ := not_not.mp (fun h => hj ((hOmit j).mp h))
    exact congrFun hKeep c
  have haOff (j : Fin 2) : a ≠ .inr (e,j) := by
    intro h
    fin_cases j
    · exact hk₀' ((Q (e,0)).injective (Subtype.ext
        (h.trans (nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,0)).symm)))
    · exact hNe (hA.symm.trans (congrArg (multicurveIncidence D) h))
  have hbOff (j : Fin 2) : b ≠ .inr (e,j) := by
    intro h
    fin_cases j
    · exact hNe ((congrArg (multicurveIncidence D) h).symm.trans hB)
    · exact hk₁' ((Q (e,1)).injective (Subtype.ext
        (h.trans (nativeMarkedShoreSlotEquiv_seam Δ κ hi hs hd hf β (e,1)).symm)))
  have hKeepSlot (x : Slot n r) (hx : ∀ j : Fin 2, x ≠ .inr (e,j))
      (j : Fin r × Fin 2) (h : x = .inr j) : κ' j.1 = κ j.1 :=
    hKeepAt j.1 (fun he => hx j.2 (h.trans (by rcases j with ⟨i,f⟩; dsimp at he; subst i; rfl)))
  have hNewA : multicurveIncidence D' a = α' v₀ :=
    original_exterior_marked_slot_reads_new_incidence Δ κ hi hs hd hf β (e,0) κ' hi' hs' hd' k₀ v₀
      (hKeepSlot a haOff) hK₀
  have hNewP : multicurveIncidence D' p = α' v₁ := by
    rw [←hm₀]
    exact original_exterior_marked_slot_reads_new_incidence Δ κ hi hs hd hf β (e,0) κ' hi' hs' hd' m₀ v₁
      (fun j h => hKeepSlot p hp j (hm₀.symm.trans h)) hM₀
  have hNewB : multicurveIncidence D' b = α' v₁ :=
    original_exterior_marked_slot_reads_new_incidence Δ κ hi hs hd hf β (e,1) κ' hi' hs' hd' k₁ v₁
      (hKeepSlot b hbOff) hK₁
  have hNewQ : multicurveIncidence D' q = α' v₀ := by
    rw [←hm₁]
    exact original_exterior_marked_slot_reads_new_incidence Δ κ hi hs hd hf β (e,1) κ' hi' hs' hd' m₁ v₀
      (fun j h => hKeepSlot q hq j (hm₁.symm.trans h)) hM₁
  have hFrame : ∃ f : Bool, α' v₀ = D'.edgeVertex (e,if f then 1 else 0) ∧
      α' v₁ = D'.edgeVertex (e,if f then 0 else 1) := by
    rcases hSides with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨false,(congrArg α' h₀).trans (α'.apply_symm_apply _),
        (congrArg α' h₁).trans (α'.apply_symm_apply _)⟩
    · exact ⟨true,(congrArg α' h₀).trans (α'.apply_symm_apply _),
        (congrArg α' h₁).trans (α'.apply_symm_apply _)⟩
  obtain ⟨flip,hF₀,hF₁⟩ := hFrame
  obtain ⟨T,hT⟩ := original_four_exterior_slots_determine_cuff_swap G G' e hOmit hNe hNe'
    (hG.trans hG'.symm) (hGflip.trans hG'flip.symm) p q a b hp hq hP hQ hA hB ha hb hAllA hAllB flip
    (hNewQ.trans hF₀) (hNewA.trans hF₀) (hNewP.trans hF₁) (hNewB.trans hF₁)
  exact ⟨⟨κ',hi',hs',hd',hKeep,hChanged,hOld,hNew,Hcomp,
    ⟨X,Y,Z,γ,U,V,U',V',hXY,hYZ,hU,hV,hUF,hVF,hUV,hY,hZ,hYnc,hZnc,
    hU',hV',hUF',hVF',hUV',hX',hY',hXnc',hYnc',hMeet⟩,flip,T,hT⟩⟩

#print axioms nonempty_original_native_geometric_four_ended_swap

end WP.V5.BoundaryRelabelProposal
