import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands
import Papers.WP.Proof.Local.SupportFibreConjugacy.Components
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy

/-! Transport a sewn marked surface into the original WP chart, keeping the
ordered waist family, actual chambers, stabilizers and original cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.TrueCutRecording WP.V5.ActualCutFibre WP.V5.Spectral.ConjugateExponentProof

private def transportRawAxis (Γ Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ]
    (E : Γ ≃* Δ) (F : ℍ ≃ᵢ ℍ) (hE : ∀ (a : Γ) (z : ℍ), E a • F z = F (a • z))
    (a : PrimitiveAxis (DeckGroup Γ) univ) : PrimitiveAxis (DeckGroup Δ) univ where
  deck := ((deckEquiv Γ).symm.trans (E.trans (deckEquiv Δ))) a.deck
  axis := F ∘ a.axis
  isometry := F.isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    let d := (deckEquiv Γ).symm a.deck
    change ((E d : Δ) : SL(2, ℝ)) • F (a.axis t) = F (a.axis (t + a.period))
    have ha : d • a.axis t = a.axis (t + a.period) := by
      change ((deckEquiv Γ d).val) (a.axis t) = _
      rw [show deckEquiv Γ d = a.deck from (deckEquiv Γ).apply_symm_apply _]
      exact a.translates t
    exact (hE d (a.axis t)).trans (congrArg F ha)
  in_domain _ := mem_univ _
  primitive b m hm hb := by
    let K := (deckEquiv Γ).symm.trans (E.trans (deckEquiv Δ))
    apply a.primitive (K.symm b) m hm
    change b ^ m = K a.deck at hb
    simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg K.symm hb

private theorem transport_waist_family
    (Γ Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ]
    (E : Γ ≃* Δ) (F : ℍ ≃ᵢ ℍ) (hE : ∀ (a : Γ) (z : ℍ), E a • F z = F (a • z))
    (Q : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (hQ : ∀ z : ℍ, Q (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (F z))
    {r : ℕ} (κ : Fin r → Classes.Primitive Γ) (hi : Function.Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ (κ i)).axis)
      (Ico 0 (Classes.length Γ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Γ (κ i)) (Classes.trace Γ (κ j))) :
    ∃ ξ : Fin r → Classes.Primitive Δ, Function.Injective ξ ∧
      (∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (ξ i)).axis)
        (Ico 0 (Classes.length Δ (ξ i)))) ∧
      (∀ i j, i ≠ j → Disjoint (Classes.trace Δ (ξ i)) (Classes.trace Δ (ξ j))) ∧
      (∀ i, Classes.length Δ (ξ i) = Classes.length Γ (κ i)) ∧
      (∀ i, Classes.trace Δ (ξ i) = Q '' Classes.trace Γ (κ i)) := by
  let a (i : Fin r) := Classes.representative Γ (κ i)
  let a' (i : Fin r) := transportRawAxis Γ Δ E F hE (a i)
  let ξ (i : Fin r) := Classes.classOf Δ (a' i)
  have hL (i : Fin r) : Classes.length Δ (ξ i) = Classes.length Γ (κ i) := Classes.length_classOf Δ (a' i)
  have hT (i : Fin r) : Classes.trace Δ (ξ i) = Q '' Classes.trace Γ (κ i) := by
    rw [Classes.trace_classOf, Classes.trace, image_image]
    change OrbitSurface.projection Δ '' range (F ∘ (a i).axis) = _
    rw [range_comp, image_image]
    exact image_congr (fun z _ => (hQ z).symm)
  refine ⟨ξ, ?_, ?_, ?_, hL, hT⟩
  · intro i j hij
    apply hi
    rw [← Classes.class_representative Γ (κ i), ← Classes.class_representative Γ (κ j)]
    apply (Classes.class_eq_iff Γ _ _).mpr
    exact (conjugateOrInverse_map ((deckEquiv Γ).symm.trans (E.trans (deckEquiv Δ))) _ _).mp
      ((Classes.class_eq_iff Δ _ _).mp hij)
  · intro i
    let b := Classes.representative Δ (ξ i)
    have hRel : conjugateOrInverse (a' i).deck b.deck :=
      (Classes.class_eq_iff Δ _ _).mp (Classes.class_representative Δ (ξ i)).symm
    apply (rawAxis_injOn_iff_of_relation Δ (a' i) b hRel).mp
    intro s hₛ t hₜ h
    apply hs i hₛ hₜ
    apply Q.injective
    change Q (OrbitSurface.projection Γ ((a i).axis s)) = Q (OrbitSurface.projection Γ ((a i).axis t))
    rw [hQ, hQ]
    exact h
  · intro i j hne
    rw [hT i, hT j]
    exact (hd i j hne).image Q.injective.injOn (subset_univ _) (subset_univ _)

private theorem native_ordered_cut_open_iff (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    {r : ℕ} (κ : Fin r → Classes.Primitive Γ) (z : ℍ) :
    z ∈ cutOpen Γ (MarkedCut.orderedCut Γ κ) ↔
      ∀ i, OrbitSurface.projection Γ z ∉ Classes.trace Γ (κ i) := by
  constructor
  · intro hz i h
    exact hz ⟨κ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h⟩
  · intro hz h
    obtain ⟨a, ha, ht⟩ := h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hz i ht

private theorem effective_cut_conjugacy
    (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ))
    (C : PSL2) (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group)
    (F : Finset (Classes.Primitive l.group)) (H : Finset (Classes.Primitive m.group))
    (z : ℍ) (hc : (fun x : ℍ => C • x) '' cutComponent l.group F z =
      cutComponent m.group H (C • z)) :
    (cutSurface Γ l F z).val.group.map (MulAut.conj C).toMonoidHom =
      (cutSurface Δ m H (C • z)).val.group := by
  let E := completeLiftedDeckEquiv Γ Δ l m C hC
  have hE (a : l.group) : (m.equivalence (E a) : PSL2) = C * (l.equivalence a : PSL2) * C⁻¹ := by
    dsimp only [E, completeLiftedDeckEquiv, MulEquiv.trans_apply]
    rw [m.equivalence.apply_symm_apply, conjugateDeckEquiv_coe]
  have hAct (a : l.group) (w : ℍ) : E a • (C • w) = C • (a • w) := by
    change ((E a : m.group) : SL(2, ℝ)) • (C • w) = C • ((a : SL(2, ℝ)) • w)
    rw [← lift_action _ m (E a), ← lift_action _ l a, hE, mul_smul, mul_smul, inv_smul_smul]
  have hStab (a : l.group) :
      E a ∈ pieceStabilizer m.group H (C • z) ↔ a ∈ pieceStabilizer l.group F z := by
    change (fun w : ℍ => E a • w) '' cutComponent m.group H (C • z) = _ ↔
      (fun w : ℍ => a • w) '' cutComponent l.group F z = _
    rw [← hc, image_image, show (fun w : ℍ => E a • (C • w)) =
      (fun w : ℍ => C • (a • w)) from funext (hAct a), ← image_image]
    exact (Set.image_injective.mpr (MulAction.injective C)).eq_iff
  ext q
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp h
    obtain ⟨a, ha, rfl⟩ := (cutSurface_mem Γ l F z p).mp hp
    exact (cutSurface_mem Δ m H (C • z) _).mpr ⟨E a, (hStab a).mpr ha, hE a⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := (cutSurface_mem Δ m H (C • z) q).mp h
    let a := E.symm b
    have ha : a ∈ pieceStabilizer l.group F z := (hStab a).mp (E.apply_symm_apply b ▸ hb)
    refine Subgroup.mem_map.mpr ⟨l.equivalence a, (cutSurface_mem Γ l F z _).mpr ⟨a, ha, rfl⟩, ?_⟩
    exact (hE a).symm.trans (congrArg (fun b : m.group => (m.equivalence b : PSL2)) (E.apply_symm_apply b))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) {g n : ℕ} (hg : Stable g n)

/-- A marked sewn surface is carried to the original WP sample by its
oriented conjugacy. The same ordered waists, their actual physical lengths,
all original cusp labels and every chamber's stabilizer are retained. -/
theorem actual_marked_sewn_window_transport
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hcA β W₀ hg)
    (ρ : MarkedRepresentation (W₀.typeData g n hg).referencePeripheral)
    (l : SL2Lift (Deck (FN.markedImage ρ)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (W : ℝ) (hW : ∀ i, Classes.length l.group (κ i) ≤ W) :
    let S := W₀.typeData g n hg
    let X := S.moduli (toUnmarkedClass ρ)
    let B := A.model g n X
    let m := chosenSourceLift B.surface
    let _ := source_lift_discrete B.surface m
    let _ := source_lift_free B.surface m
    ∃ (σ : Window B r W) (C : PSL2)
      (hC : (FN.markedImage ρ).val.group.map (MulAut.conj C).toMonoidHom = (SB.group g n hg X).val.group),
      let ξ := nativeTuple B (hcA g n X) m σ
      let F := MarkedCut.orderedCut l.group κ
      let J := MarkedCut.orderedCut m.group ξ
      (∀ i, B.curves.length (σ.val i) = Classes.length l.group (κ i)) ∧
      (∀ i, Classes.trace m.group (ξ i) =
        completeLiftedConjugacy (FN.markedImage ρ) (SB.group g n hg X) l m C hC ''
          Classes.trace l.group (κ i)) ∧
      ((fun z : ℍ => C • z) '' cutOpen l.group F = cutOpen m.group J) ∧
      (∀ z ∈ cutOpen l.group F,
        (fun y : ℍ => C • y) '' pieceDomain l.group F z = pieceDomain m.group J (C • z) ∧
        (cutSurface (FN.markedImage ρ) l F z).val.group.map (MulAut.conj C).toMonoidHom =
          (cutSurface (SB.group g n hg X) m J (C • z)).val.group) ∧
      ∀ j, ∃ d : sourceDeck B.surface,
        let a : PSL2 := (m.equivalence (cuspClassPrimitive m.group (β X j)).val).val
        let b : PSL2 := C * ρ.val.hom (S.referencePeripheral.generator j) * C⁻¹
        a = d.val * b * d.val⁻¹ ∨ a = d.val * b⁻¹ * d.val⁻¹ := by
  let S := W₀.typeData g n hg
  let X := S.moduli (toUnmarkedClass ρ)
  let B := A.model g n X
  let m := chosenSourceLift B.surface
  let _ := source_lift_discrete B.surface m
  let _ := source_lift_free B.surface m
  let Γ := FN.markedImage ρ
  let Δ := SB.group g n hg X
  obtain ⟨h, hGroup, hCusp⟩ := S.sameSource ρ
  let C := h⁻¹
  have hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp hp
      change h⁻¹ * a * (h⁻¹)⁻¹ = p at he
      rw [inv_inv] at he
      apply (hGroup p).mpr
      rw [← he, show h * (h⁻¹ * a * h) * h⁻¹ = a by group]
      exact ha
    · intro hp
      refine Subgroup.mem_map.mpr ⟨h * p * h⁻¹, (hGroup p).mp hp, ?_⟩
      change h⁻¹ * (h * p * h⁻¹) * (h⁻¹)⁻¹ = p
      group
  let E := completeLiftedDeckEquiv Γ Δ l m C hC
  let Q := completeLiftedConjugacy Γ Δ l m C hC
  obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective C
  let f : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul M
  have hE (a : l.group) (z : ℍ) : E a • f z = f (a • z) := by
    change ((E a : m.group) : SL(2, ℝ)) • (M • z) = M • ((a : SL(2, ℝ)) • z)
    rcases completeLiftedDeckEquiv_sign Γ Δ l m C hC M hM a with he | he
    · rw [show ((E a : m.group) : SL(2, ℝ)) = _ from he, mul_smul, mul_smul, inv_smul_smul]
    · rw [show ((E a : m.group) : SL(2, ℝ)) = _ from he, Axial.neg_smul,
        mul_smul, mul_smul, inv_smul_smul]
  have hQ (z : ℍ) : Q (OrbitSurface.projection l.group z) = OrbitSurface.projection m.group (f z) := by
    rw [completeLiftedConjugacy_projection, ← hM]
    rfl
  obtain ⟨ξ, hξi, hξs, hξd, hL, hT⟩ := transport_waist_family l.group m.group E f hE Q hQ κ hi hs hd
  let K := primitiveEquiv B.surface (hcA g n X) B.curves m
  let σ₀ (i : Fin r) := K.symm (ξ i)
  have hK (i : Fin r) : K (σ₀ i) = ξ i := K.apply_symm_apply _
  have hLength (i : Fin r) : B.curves.length (σ₀ i) = Classes.length l.group (κ i) := by
    rw [← primitiveEquiv_length B.surface (hcA g n X) B.curves m (σ₀ i), hK]
    exact hL i
  let σ : Window B r W := ⟨σ₀, K.symm.injective.comp hξi, by
    intro i
    apply (primitiveEquiv_simpleTrace_iff B (hcA g n X) m (σ₀ i)).mpr
    change InjOn (OrbitSurface.projection m.group ∘ (Classes.representative m.group (K (σ₀ i))).axis)
      (Ico 0 (Classes.length m.group (K (σ₀ i))))
    rw [hK]
    exact hξs i, by
    intro i j hne
    apply (primitiveEquiv_disjoint_iff B.surface (hcA g n X) B.curves m (σ₀ i) (σ₀ j)).mp
    change Disjoint (Classes.trace m.group (K (σ₀ i))) (Classes.trace m.group (K (σ₀ j)))
    rw [hK, hK]
    exact hξd i j hne, fun i => (hLength i).trans_le (hW i)⟩
  have hNative : nativeTuple B (hcA g n X) m σ = ξ := funext hK
  let F := MarkedCut.orderedCut l.group κ
  let J := MarkedCut.orderedCut m.group ξ
  have hOpen : (fun z : ℍ => C • z) '' cutOpen l.group F = cutOpen m.group J := by
    ext target
    obtain ⟨z, rfl⟩ := (Homeomorph.smul C).surjective target
    change (C • z) ∈ (fun w : ℍ => C • w) '' cutOpen l.group F ↔ _
    rw [(MulAction.injective C).mem_set_image, native_ordered_cut_open_iff, native_ordered_cut_open_iff]
    apply forall_congr'
    intro i
    rw [hT i]
    change _ ↔ OrbitSurface.projection m.group (C • z) ∉ Q '' Classes.trace l.group (κ i)
    rw [← completeLiftedConjugacy_projection Γ Δ l m C hC z]
    exact not_congr Q.injective.mem_set_image.symm
  refine ⟨σ, C, hC, hLength, ?_, ?_, ?_, ?_⟩
  · rw [hNative]
    exact hT
  · rw [hNative]
    exact hOpen
  · rw [hNative]
    intro z hz
    have hc := (WP.V5.Local.SupportFibreConjugacy.homeomorph_image_connectedComponentIn
      (Homeomorph.smul C) (cutOpen l.group F) z hz).trans
        (congrArg (fun U => connectedComponentIn U (C • z)) hOpen)
    refine ⟨?_, effective_cut_conjugacy Γ Δ l m C hC F J z hc⟩
    exact ((Homeomorph.smul C).image_closure _).trans (congrArg closure hc)
  · intro j
    obtain ⟨b, hb⟩ := hCusp j
    let d₀ : sourceDeck B.surface := ⟨C * ρ.val.hom b * C⁻¹, by
      apply (hGroup _).mpr
      change h * (h⁻¹ * ρ.val.hom b * (h⁻¹)⁻¹) * h⁻¹ ∈ ρ.val.hom.range
      rw [show h * (h⁻¹ * ρ.val.hom b * (h⁻¹)⁻¹) * h⁻¹ = ρ.val.hom b by group]
      exact ⟨b, rfl⟩⟩
    obtain ⟨d, hd | hd⟩ := hLabels X j
    · refine ⟨d * d₀, Or.inl ?_⟩
      change _ = (d.val * d₀.val) * (C * ρ.val.hom (S.referencePeripheral.generator j) * C⁻¹) *
        (d.val * d₀.val)⁻¹
      rw [hd, hb]
      dsimp only [d₀, C]
      group
      rfl
    · refine ⟨d * d₀, Or.inr ?_⟩
      change _ = (d.val * d₀.val) * (C * ρ.val.hom (S.referencePeripheral.generator j) * C⁻¹)⁻¹ *
        (d.val * d₀.val)⁻¹
      rw [hd, hb]
      dsimp only [d₀, C]
      group
      rfl

end WP.V5.Stage1.DisjointCarriers
