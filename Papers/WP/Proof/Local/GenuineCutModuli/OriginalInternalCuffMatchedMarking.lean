import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberDeckRebasing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedChamberCuffComparison
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberAmbientWaistLift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure
import Papers.WP.Proof.Local.BorderedSource.NativeSimpleAxis
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy

/-! Match the exact based physical ambient cuff to the inherited cuff of
the original child by conjugating its inclusion in the ambient deck group. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.CuspOpening
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)

variable (Γ : SurfaceGroup) {r : ℕ} (A : Fin r → PSLAxis Γ) (c : Vertex Γ A)
  (S : CofiniteSurfaceGroup) (a : PSLAxis S.val) (D : CutSides a)
  (p : PSLAxis Γ) (E : CutSides p)

local notation "G" c:max => componentSurface Γ A c
local notation "U" c:max => CutTree.componentRegion Γ A c
local notation "incl" c:max => Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c))

private theorem original_ambient_axis_range_for_signed_word
    (b : PSLAxis (G c)) (d : Deck Γ)
    (h : (incl c) b.deck = d*p.deck*d⁻¹ ∨ (incl c) b.deck = d*p.deck⁻¹*d⁻¹) :
    range b.axis = (fun z : ℍ => (d : PSL2) • z) '' range p.axis := by
  rw [←axisSet_eq_range (b.deck : PSL2) b.axis b.isometry b.period b.period_pos b.translates,
    ←axisSet_eq_range (p.deck : PSL2) p.axis p.isometry p.period p.period_pos p.translates]
  rcases h with h | h
  · have h' := congrArg Subtype.val h
    change (b.deck : PSL2) = (d : PSL2)*(p.deck : PSL2)*(d : PSL2)⁻¹ at h'
    rw [h',axisSet_conjugate]
  · have h' := congrArg Subtype.val h
    change (b.deck : PSL2) = (d : PSL2)*(p.deck : PSL2)⁻¹*(d : PSL2)⁻¹ at h'
    rw [h',axisSet_conjugate,axisSet_inv]

/-- The marked internal cuff matches the literal ambient based axis.
The conjugated restriction has both original shore subgroups and every
original transporter of one shore to the other. -/
theorem exists_original_internal_cuff_matched_marking
    (f : Deck S.val ≃* Deck (G c)) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Deck S.val) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (b : PSLAxis (G c)) (hInside : range b.axis ⊆ U c)
    (hLocal : pslConjugateOrInverse (f a.deck) b.deck)
    (hAmbient : pslConjugateOrInverse p.deck ((incl c) b.deck))
    (ha : InjOn (projection S.val ∘ a.axis) (Ico 0 a.period))
    (hCut : IsSimpleCut Γ (Fin.snoc A p)) :
    let J := (incl c).comp f.toMonoidHom
    ∃ (d : Deck Γ) (s : ℤ) (flip : Bool), (s = 1 ∨ s = -1) ∧
      let J' := (MulAut.conj d).toMonoidHom.comp J
      J' a.deck = p.deck^s ∧
      (∀ g ∈ FN.componentStabilizer a D.left,
        J' g ∈ FN.componentStabilizer p (if flip then E.right else E.left)) ∧
      (∀ g ∈ FN.componentStabilizer a D.right,
        J' g ∈ FN.componentStabilizer p (if flip then E.left else E.right)) ∧
      ∀ g : Deck S.val,
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right →
        (fun z : ℍ => (J' g : PSL2) • z) '' FN.componentRegion p (if flip then E.right else E.left) =
          FN.componentRegion p (if flip then E.left else E.right) := by
  intro J
  obtain ⟨k,hk⟩ := hAmbient
  let c' := componentAction Γ A k⁻¹ c
  have hRange := original_ambient_axis_range_for_signed_word Γ A c p b k hk
  have hInside' : range p.axis ⊆ U c' := by
    intro z hz
    change z ∈ CutTree.componentRegion Γ A (componentAction Γ A k⁻¹ c)
    rw [componentRegion_move]
    have hx : (k : PSL2) • z ∈ range b.axis := hRange.symm ▸ mem_image_of_mem _ hz
    exact ⟨(k : PSL2) • z,hInside hx,by simp only [Subgroup.coe_inv,inv_smul_smul]⟩
  have hp : InjOn (projection Γ ∘ p.axis) (Ico 0 p.period) := by
    change InjOn (fun t => projection Γ (p.axis t)) (Ico 0 p.period)
    simpa only [Fin.snoc_last] using hCut.1 (Fin.last r)
  obtain ⟨β,hAxis,_,hDeck,hSimple⟩ :=
    original_based_chamber_waist_same_primitive Γ A c' p hp hInside'
  let h := original_rebased_chamber_deck_equiv Γ A c k⁻¹
  let f₁ := f.trans h
  let F₁ := F.trans (Homeomorph.smul ((k : PSL2)⁻¹))
  have hF₁ : IsotopicToIdentity F₁ := opening_isotopy_trans hF (psl_smul_isotopicToIdentity _)
  have hAct₁ (d : Deck S.val) (z : ℍ) : F₁ ((d : PSL2) • z) = (f₁ d : PSL2) • F₁ z := by
    change (k : PSL2)⁻¹ • F ((d : PSL2) • z) = (h (f d) : PSL2) • ((k : PSL2)⁻¹ • F z)
    rw [hAct]
    exact original_rebased_chamber_deck_equiv_action Γ A c k⁻¹ (f d) (F z)
  have hNative (d : Deck (G c)) : (incl c') (h d) = k⁻¹ * (incl c) d * k := by
    apply Subtype.ext
    change (h d : PSL2) = _
    rw [original_rebased_chamber_deck_equiv_val,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,inv_inv]
    rfl
  have hSigned : pslConjugateOrInverse (h b.deck) β.deck := by
    have hWord := hNative b.deck
    rcases hk with hk | hk
    · have he : (incl c') (h b.deck) = p.deck := by rw [hWord,hk]; group
      have he' : h b.deck = β.deck := Subtype.ext (congrArg (fun w : Deck Γ => (w : PSL2)) (he.trans hDeck.symm))
      rw [he']
      exact pslConjugateOrInverse_equivalence.refl _
    · have he : (incl c') (h b.deck) = p.deck⁻¹ := by rw [hWord,hk]; group
      have hInv : (incl c') β.deck⁻¹ = p.deck⁻¹ := (map_inv (incl c') β.deck).trans (congrArg Inv.inv hDeck)
      have he' : h b.deck = β.deck⁻¹ :=
        Subtype.ext (congrArg (fun w : Deck Γ => (w : PSL2)) (he.trans hInv.symm))
      exact ⟨1,Or.inr (by rw [he',inv_inv,one_mul,inv_one,mul_one])⟩
  obtain ⟨g,hg⟩ := pslConjugateOrInverse_equivalence.trans (pslConjugateOrInverse_map h hLocal) hSigned
  let f₂ := f₁.trans (MulAut.conj g)
  let F₂ := F₁.trans (Homeomorph.smul (g : PSL2))
  have hF₂ : IsotopicToIdentity F₂ := opening_isotopy_trans hF₁ (psl_smul_isotopicToIdentity _)
  have hAct₂ (d : Deck S.val) (z : ℍ) : F₂ ((d : PSL2) • z) = (f₂ d : PSL2) • F₂ z := by
    change (g : PSL2) • F₁ ((d : PSL2) • z) = (MulAut.conj g (f₁ d) : PSL2) • ((g : PSL2) • F₁ z)
    rw [hAct₁,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,mul_smul,inv_smul_smul]
  let d := (incl c') g * k⁻¹
  have hJ (e : Deck S.val) : (incl c') (f₂ e) = d * J e * d⁻¹ := by
    change (incl c') (g * h (f e) * g⁻¹) = d * ((incl c) (f e)) * d⁻¹
    calc
      _ = (incl c') g * ((incl c') (h (f e))) * ((incl c') g)⁻¹ := by simp only [map_mul,map_inv]
      _ = _ := by
        rw [hNative (f e)]
        dsimp only [d]
        group
  have hChoose : ∃ (β' : PSLAxis (G c')) (s : ℤ), (s = 1 ∨ s = -1) ∧
      β'.deck = f₂ a.deck ∧ range β'.axis = range p.axis ∧
      InjOn (projection (G c') ∘ β'.axis) (Ico 0 β'.period) ∧ (incl c') (f₂ a.deck) = p.deck^s := by
    rcases hg with hg | hg
    · change β.deck = f₂ a.deck at hg
      have hFin : (incl c') (f₂ a.deck) = p.deck := (congrArg (incl c') hg).symm.trans hDeck
      exact ⟨β,1,Or.inl rfl,hg,congrArg range hAxis,hSimple,hFin.trans (zpow_one _).symm⟩
    · have hWord : β.deck = (f₂ a.deck)⁻¹ := by
        calc
          β.deck = g * (f₁ a.deck)⁻¹ * g⁻¹ := hg
          _ = (g * f₁ a.deck * g⁻¹)⁻¹ := by group
          _ = (f₂ a.deck)⁻¹ := rfl
      let β' := signedTranslatedPSLAxis β 1 true
      have hβ' : β'.deck = β.deck⁻¹ := by
        simp only [β',signedTranslatedPSLAxis,ite_true,one_mul,inv_one,mul_one]
      refine ⟨β',-1,Or.inr rfl,hβ'.trans ((congrArg Inv.inv hWord).trans (inv_inv _)),?_,?_,?_⟩
      · rw [signedTranslatedPSLAxis_range,hAxis]
        simp only [Subgroup.coe_one,one_smul,image_id']
      · exact marked_axis_simple_of_same_class β β' ⟨1,Or.inr (by rw [hβ',one_mul,inv_one,mul_one])⟩ rfl hSimple
      · have hFin : f₂ a.deck = β.deck⁻¹ := ((congrArg Inv.inv hWord).trans (inv_inv _)).symm
        calc
          _ = (incl c') β.deck⁻¹ := congrArg (incl c') hFin
          _ = ((incl c') β.deck)⁻¹ := map_inv (incl c') β.deck
          _ = _ := (congrArg Inv.inv hDeck).trans (zpow_neg_one _).symm
  obtain ⟨β',s,hs,hDeck',hAxis',hSimple',hPrimitive⟩ := hChoose
  have hp₀ : (Fin.snoc A p : Fin (r+1) → PSLAxis Γ) (Fin.last r) = p := by simp only [Fin.snoc_last]
  obtain ⟨flip,hLeft,hRight,hMove⟩ := original_straightened_chamber_waist_embeddings_and_transport Γ A c'
    a D β' p f₂ (hp₀.symm ▸ E) hCut ha hSimple' hDeck' hAxis' hInside' F₂ hF₂ hAct₂
  refine ⟨d,s,flip,hs,?_⟩
  have hMap : (MulAut.conj d).toMonoidHom.comp J = (incl c').comp f₂.toMonoidHom :=
    MonoidHom.ext fun e => (hJ e).symm
  rw [hMap]
  let comparesShore (q : PSLAxis Γ) (D₀ : CutSides q) : Prop :=
    (∀ g ∈ FN.componentStabilizer a D.left,
      (incl c') (f₂ g) ∈ FN.componentStabilizer q (if flip then D₀.right else D₀.left)) ∧
    (∀ g ∈ FN.componentStabilizer a D.right,
      (incl c') (f₂ g) ∈ FN.componentStabilizer q (if flip then D₀.left else D₀.right)) ∧
    ∀ g : Deck S.val,
      (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right →
      (fun z : ℍ => ((incl c') (f₂ g) : PSL2) • z) '' FN.componentRegion q
        (if flip then D₀.right else D₀.left) = FN.componentRegion q (if flip then D₀.left else D₀.right)
  have hTransport (q : PSLAxis Γ) (hq : q = p) : comparesShore q (hq.symm ▸ E) → comparesShore p E := by
    cases hq
    exact id
  exact ⟨hPrimitive,hTransport _ hp₀ ⟨hLeft,hRight,hMove⟩⟩

end WP.V5.GenuineChildCut
