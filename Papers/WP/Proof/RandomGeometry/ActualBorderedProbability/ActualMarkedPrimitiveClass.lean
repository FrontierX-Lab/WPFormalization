import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCuspGeometry
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel

/-! The primitive classes on each actual complete marked quotient are
equivalent to one fixed reference index, with the exact physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.CoreSL WP.V5.Local.BasedCarrier WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource (pslConjugateOrInverse_map)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

/-- The actual cofinite geometric group of a genuine marked point. -/
abbrev cofiniteMarkedImage (ρ : FN.MarkedRepresentation P) : CofiniteSurfaceGroup :=
  ⟨FN.markedImage ρ,ρ.property.cofinite⟩

/-- Type preservation on the original complete marking preserves axial
words in both directions. -/
theorem actual_marked_image_axial_iff (ρ : FN.MarkedRepresentation P) (d : Deck R.val) :
    IsAxial ((markedImageDeckEquiv ρ d : Deck (FN.markedImage ρ)) : PSL2) ↔
      IsAxial (d : PSL2) := by
  let E := markedImageDeckEquiv ρ
  by_cases hd : d = 1
  · subst d
    rw [map_one]
    rfl
  have hd₀ : (d : PSL2) ≠ 1 := fun he => hd (Subtype.ext he)
  have hd₁ : (E d : PSL2) ≠ 1 := fun he => hd (E.injective ((Subtype.ext he).trans E.map_one.symm))
  have h₀ := parabolic_iff_not_axial_of_deck R.val d d.property hd₀
  have h₁ := parabolic_iff_not_axial_of_deck (FN.markedImage ρ) (E d) (E d).property hd₁
  have ht : IsParabolicPSL (E d : PSL2) ↔ IsParabolicPSL (d : PSL2) :=
    ρ.property.typePreserving d
  exact not_iff_not.mp ((h₁.symm.trans ht).trans h₀)

/-- The genuine primitive axis determined by an actually transported word. -/
def transportedOriginalPrimitiveAxis {Γ Η : SurfaceGroup}
    (e : Deck Γ ≃* Deck Η) (a : PSLAxis Γ) (h : IsAxial (e a.deck : PSL2)) :
    {b : PSLAxis Η // b.deck = e a.deck} :=
  Classical.choice <| by
    obtain ⟨f,hf,T,hT,hMove⟩ := h
    refine ⟨⟨⟨e a.deck,f,hf,T,hT,hMove,?_⟩,rfl⟩⟩
    intro d m hm he
    apply a.primitive (e.symm d) m hm
    simpa only [map_pow,e.symm_apply_apply] using congrArg e.symm he

section NativeWord

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]

/-- Equality of the native primitive class is precisely the equality of
the unoriented word of the same two actual primitive axes. -/
theorem native_primitive_class_eq_iff_referenceWordClass (a b : PSLAxis Γ) :
    Classes.classOf l.group (nativePrimitiveAxis Γ l a) =
        Classes.classOf l.group (nativePrimitiveAxis Γ l b) ↔
      referenceWordClass a.deck = referenceWordClass b.deck := by
  rw [Classes.class_eq_iff,referenceWordClass_eq_iff]
  let e := axisDeckEquiv Γ l
  have hDeck (u : PSLAxis Γ) : (nativePrimitiveAxis Γ l u).deck = e.symm u.deck := rfl
  constructor
  · rintro ⟨d,hd | hd⟩
    · exact ⟨e d,Or.inl (by
        simpa only [hDeck,map_mul,map_inv,MulEquiv.apply_symm_apply]
          using congrArg e hd)⟩
    · exact ⟨e d,Or.inr (by
        simpa only [hDeck,map_mul,map_inv,MulEquiv.apply_symm_apply]
          using congrArg e hd)⟩
  · rintro ⟨d,hd | hd⟩
    · exact ⟨e.symm d,Or.inl (by
        simpa only [hDeck,map_mul,map_inv] using congrArg e.symm hd)⟩
    · exact ⟨e.symm d,Or.inr (by
        simpa only [hDeck,map_mul,map_inv] using congrArg e.symm hd)⟩

/-- The literal primitive class injects into all unoriented original deck
words by taking the original word of any of its physical axes. -/
theorem native_reference_word_injective :
    Function.Injective (fun c : Classes.Primitive l.group =>
      referenceWordClass (nativeReferencePSLAxis Γ l c).deck) := by
  intro a b hab
  have h := (native_primitive_class_eq_iff_referenceWordClass Γ l _ _).mpr hab
  have ha := congrFun (prescribedNativeTuple_nativeReferencePSLAxis Γ l (fun _ : Fin 1 => a)) 0
  have hb := congrFun (prescribedNativeTuple_nativeReferencePSLAxis Γ l (fun _ : Fin 1 => b)) 0
  exact ha.symm.trans (h.trans hb)

end NativeWord

variable (l : SL2Lift (Deck R.val)) [IsCancelSMul l.group ℍ]
  (ρ : FN.MarkedRepresentation P)
  (k : SL2Lift (Deck (FN.markedImage ρ))) [IsCancelSMul k.group ℍ]

/-- Use the same original marked word to select its unique unoriented
primitive class on the actual marked surface. -/
def actualMarkedPrimitiveClass (c : Classes.Primitive l.group) : Classes.Primitive k.group :=
  let a := nativeReferencePSLAxis R.val l c
  let h : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  let b := transportedOriginalPrimitiveAxis (markedImageDeckEquiv ρ) a
    ((actual_marked_image_axial_iff ρ a.deck).mpr h)
  Classes.classOf k.group (nativePrimitiveAxis (FN.markedImage ρ) k b.val)

theorem actual_marked_primitive_class_word (c : Classes.Primitive l.group) :
    referenceWordClass (nativeReferencePSLAxis (FN.markedImage ρ) k
        (actualMarkedPrimitiveClass l ρ k c)).deck =
      transportedReferenceWordEquiv (markedImageDeckEquiv ρ)
        (referenceWordClass (nativeReferencePSLAxis R.val l c).deck) := by
  let a := nativeReferencePSLAxis R.val l c
  let h : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  let b := transportedOriginalPrimitiveAxis (markedImageDeckEquiv ρ) a
    ((actual_marked_image_axial_iff ρ a.deck).mpr h)
  change referenceWordClass
    (nativeReferencePSLAxis (FN.markedImage ρ) k
      (Classes.classOf k.group (nativePrimitiveAxis (FN.markedImage ρ) k b.val))).deck =
    referenceWordClass (markedImageDeckEquiv ρ a.deck)
  rw [original_referenceWordClass_native_axis,b.property]

/-- The fixed reference index enumerates each actual primitive class
exactly once. It includes nonsimple classes. -/
def actualMarkedPrimitiveEquiv : Classes.Primitive l.group ≃ Classes.Primitive k.group := by
  let e := markedImageDeckEquiv ρ
  let E := transportedReferenceWordEquiv e
  refine Equiv.ofBijective (actualMarkedPrimitiveClass l ρ k) ⟨?_,?_⟩
  · intro a b hab
    apply native_reference_word_injective R.val l
    apply E.injective
    rw [← actual_marked_primitive_class_word l ρ k a,
      ← actual_marked_primitive_class_word l ρ k b,hab]
  · intro c
    let b := nativeReferencePSLAxis (FN.markedImage ρ) k c
    let hb : IsAxial (b.deck : PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
    have hAx : IsAxial (e.symm b.deck : PSL2) := by
      apply (actual_marked_image_axial_iff ρ (e.symm b.deck)).mp
      change IsAxial (e (e.symm b.deck) : PSL2)
      rwa [e.apply_symm_apply]
    let a := transportedOriginalPrimitiveAxis e.symm b hAx
    refine ⟨Classes.classOf l.group (nativePrimitiveAxis R.val l a.val),?_⟩
    apply native_reference_word_injective (FN.markedImage ρ) k
    change referenceWordClass (nativeReferencePSLAxis (FN.markedImage ρ) k
      (actualMarkedPrimitiveClass l ρ k
        (Classes.classOf l.group (nativePrimitiveAxis R.val l a.val)))).deck =
      referenceWordClass b.deck
    rw [actual_marked_primitive_class_word l ρ k,original_referenceWordClass_native_axis,a.property]
    change referenceWordClass (e (e.symm b.deck)) = referenceWordClass b.deck
    rw [e.apply_symm_apply]

/-- The word used to count physical curves has the exact period of the
corresponding primitive axis on the original complete marked group. -/
theorem actual_marked_primitive_equiv_length (c : Classes.Primitive l.group) :
    Classes.length k.group (actualMarkedPrimitiveEquiv l ρ k c) =
      pslWaistLength (ρ.val.hom (nativeReferencePSLAxis R.val l c).deck) := by
  let a := nativeReferencePSLAxis R.val l c
  let h : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  let b := transportedOriginalPrimitiveAxis (markedImageDeckEquiv ρ) a
    ((actual_marked_image_axial_iff ρ a.deck).mpr h)
  change Classes.length k.group (Classes.classOf k.group
      (nativePrimitiveAxis (FN.markedImage ρ) k b.val)) = _
  rw [Classes.length_classOf]
  change b.val.period = pslWaistLength ((markedImageDeckEquiv ρ a.deck : Deck _) : PSL2)
  calc
    b.val.period = pslWaistLength (b.val.deck : PSL2) :=
      (pslWaistLength_eq_period _ _ b.val.isometry _ b.val.period_pos b.val.translates).symm
    _ = _ := congrArg (fun d : Deck (FN.markedImage ρ) => pslWaistLength (d : PSL2)) b.property

end WP.V5.GenuineChildCut
