import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafOriginFoldProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCNoFixedCuffChamber
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPrimitive
import Papers.WP.Proof.Local.ParabolicCut.Ellipticity

/-! The two child words stabilize one actual chamber of their own cuff.
The original root fold stabilizes the other chamber. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead SideDevelopment
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.ParabolicCut WP.V5.Local.BorderedSource

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_original_leaf_fixed_chamber {t : FiniteTree}
    (D : DevelopingRealization (.inl t)) {r : ℕ}
    (a : Fin r → PSLAxis (actualGroup D.atlas D.holonomy)) (v : OpeningFoldIndex t) :
    ∃ c, componentAction _ a (actualFiniteLeafDeck D.atlas D.holonomy v) c = c := by
  let Γ := actualGroup D.atlas D.holonomy
  have hn : actualFiniteLeafDeck D.atlas D.holonomy v ≠ 1 :=
    (actualFiniteLeafDeck_primitive D.atlas D.holonomy v).1
  apply parabolic_fixes_component Γ a _ hn
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (D.atlas.chart v.val)
  change q P = D.atlas.chart v.val at hP
  refine ⟨P*leafTranslationSL*P⁻¹,?_,?_⟩
  · change q (P*leafTranslationSL*P⁻¹) = foldGenerator D.atlas v.val
    rw [map_mul,map_mul,map_inv,hP]
    rfl
  · rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
    norm_num [Matrix.trace_fin_two,leafTranslationSL]

private theorem bc_original_leaf_words_generate_fixes {t : FiniteTree}
    (D : DevelopingRealization (.inl t)) {r : ℕ}
    (a : Fin r → PSLAxis (actualGroup D.atlas D.holonomy))
    (x : Vertex _ a)
    (h : ∀ v : OpeningFoldIndex t,
      componentAction _ a (actualFiniteLeafDeck D.atlas D.holonomy v) x = x) :
    ∀ g, componentAction _ a g x = x := by
  let F := finiteOriginFoldWords D
  let S := WP.V5.Local.CutTree.componentStabilizer (actualGroup D.atlas D.holonomy) a x
  have hLeaf (v : OpeningFoldIndex t) : F (FreeGroup.of v) ∈ S := by
    have he : F (FreeGroup.of v) = actualFiniteLeafDeck D.atlas D.holonomy v := by
      apply Subtype.ext
      change (finiteOriginFoldWords D (FreeGroup.of v) : PSL2) = _
      rw [finiteOriginFoldWords_coe,openingFoldHom,FreeGroup.lift_apply_of,
        openingFoldGenerator_zero]
      rfl
    rw [he]
    exact h v
  intro g
  obtain ⟨w,rfl⟩ := F.surjective g
  change F w ∈ S
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; exact S.one_mem
  | of v => exact hLeaf v
  | inv_of v hv => rw [map_inv]; exact S.inv_mem hv
  | mul u v hu hv => rw [map_mul]; exact S.mul_mem hu hv

set_option maxHeartbeats 850000 in
-- The side readout compares the actual labelled quotient, cuff and tree stabilizers.
set_option backward.isDefEq.respectTransparency false in
/-- Relative to the genuine labelled reference cuff, the two original
children and the original root are on the two opposite cut sides. -/
theorem exists_actual_bc_two_leaf_original_cut_sides (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let T := actualBCTwoLeafCofinite p R
    let P : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (WP.V5.Local.Statements.pantsDimension 0 4) := ⟨0,by decide⟩
    let L : OpeningFoldIndex t := ⟨addressVertex (.inl t) [false] (by rfl),by rfl⟩
    let R₁ : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let O : OpeningFoldIndex t := ⟨rootVertex (.inl t),by rfl⟩
    let l := actualFiniteLeafDeck D H L
    let r := actualFiniteLeafDeck D H R₁
    let o := actualFiniteLeafDeck D H O
    ∃ E : ReferencePants T P 0,
      let a := E.axis i
      let S := E.sides i
      a.deck = l*r ∧ SeparatingPresentation.{0} S ∧
        ((l ∈ FN.componentStabilizer a S.left ∧ r ∈ FN.componentStabilizer a S.left ∧
            o ∈ FN.componentStabilizer a S.right) ∨
          (l ∈ FN.componentStabilizer a S.right ∧ r ∈ FN.componentStabilizer a S.right ∧
            o ∈ FN.componentStabilizer a S.left)) := by
  intro t D H T P i L R₁ O l r o
  obtain ⟨E,hE,_,⟨hSep⟩⟩ := exists_actual_bc_two_leaf_reference_pants p hp R
  let a := E.axis i
  let S := E.sides i
  let cut := fun _ : Fin 1 => a
  let Γ := T.val
  let F := actualSingleCutComponentEquiv Γ a
  let xL := F S.left
  let xR := F S.right
  have hDeck : a.deck = l*r := hE
  have hSimp : IsSimpleCut Γ cut := by
    refine ⟨fun _ => E.simple i,?_⟩
    exact fun j k h => (h (Subsingleton.elim j k)).elim
  have hFixL : ∃ c, componentAction Γ cut l c = c := bc_original_leaf_fixed_chamber R.geometry cut L
  have hFixR : ∃ c, componentAction Γ cut r c = c :=
    bc_original_leaf_fixed_chamber R.geometry cut R₁
  have hFixO : ∃ c, componentAction Γ cut o c = c := bc_original_leaf_fixed_chamber R.geometry cut O
  have hFixA : ∃ c, componentAction Γ cut a.deck c = c := by
    refine ⟨xL,?_⟩
    change a.deck ∈ MulAction.stabilizer (Deck Γ) (F S.left)
    rw [actualSingleCutComponentEquiv_stabilizer]
    apply S.edgeLeft
    rw [S.edgeCyclic]
    exact Subgroup.mem_zpowers a.deck
  let aDeck : Deck (actualGroup D H) := a.deck
  have haDeck : aDeck = l*r := hDeck
  have hFixOA : ∃ c, componentAction Γ cut (o*aDeck) c = c := by
    obtain ⟨hn,M,hM,hTr⟩ := actual_bc_two_leaf_root_child_product_parabolic p hp D
    change (o*(l*r) : Deck Γ).val ≠ 1 at hn
    change q M = (o*(l*r) : Deck Γ).val at hM
    rw [haDeck]
    apply parabolic_fixes_component Γ cut _
    · exact fun he => hn (congrArg Subtype.val he)
    · exact ⟨M,hM,by rw [hTr,abs_of_nonneg zero_le_two]⟩
  have hFixLR := hFixA
  rw [hDeck] at hFixLR
  obtain ⟨x,hL,hR⟩ := bc_original_cut_common_fixed_of_product Γ cut hSimp l r hFixL hFixR hFixLR
  obtain ⟨y,hO,hYA⟩ :=
    bc_original_cut_common_fixed_of_product Γ cut hSimp o aDeck hFixO hFixA hFixOA
  have hXA : componentAction Γ cut a.deck x = x := by
    rw [hDeck,map_mul,Equiv.Perm.mul_apply,hR,hL]
  have hDifferent : x ≠ y := by
    intro he
    apply actual_bc_single_cuff_no_global_fixed_chamber Γ a S (E.simple i)
      R.geometry.orbitGeometry T.property x
    apply bc_original_leaf_words_generate_fixes R.geometry cut x
    intro v
    rcases actual_bc_two_leaf_fold_index_cases p v with hv | hv | hv
    · have h := (Subtype.ext hv : v = O)
      rw [h,he]
      exact hO
    · have h := (Subtype.ext hv : v = L)
      rwa [h]
    · have h := (Subtype.ext hv : v = R₁)
      rwa [h]
  have hSideX : x = xL ∨ x = xR :=
    bc_original_cuff_fixed_vertex_is_adjacent Γ a S (E.simple i) x hXA
  have hSideY : y = xL ∨ y = xR :=
    bc_original_cuff_fixed_vertex_is_adjacent Γ a S (E.simple i) y hYA
  have hMember (g : Deck Γ) (c : FN.CutComponent a)
      (h : componentAction Γ cut g (F c) = F c) : g ∈ FN.componentStabilizer a c := by
    rw [←actualSingleCutComponentEquiv_stabilizer Γ a c]
    exact h
  refine ⟨E,hDeck,hSep,?_⟩
  rcases hSideX with hx | hx
  · have hy : y = xR := hSideY.resolve_left (fun h => hDifferent (hx.trans h.symm))
    have hx' : x = F S.left := hx
    have hy' : y = F S.right := hy
    exact Or.inl ⟨hMember l S.left (hx' ▸ hL),hMember r S.left (hx' ▸ hR),
      hMember o S.right (hy' ▸ hO)⟩
  · have hy : y = xL := hSideY.resolve_right (fun h => hDifferent (hx.trans h.symm))
    have hx' : x = F S.right := hx
    have hy' : y = F S.left := hy
    exact Or.inr ⟨hMember l S.right (hx' ▸ hL),hMember r S.right (hx' ▸ hR),
      hMember o S.left (hy' ▸ hO)⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
