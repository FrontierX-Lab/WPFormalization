import Papers.WP.Proof.Spectral.Funnel.WaistBorel.FixedClasses

/-! Complete ORIGINAL oriented primitive catalogue at every physical waist,
identified with the active part of ONE fixed countable conjugacy quotient.
All class choices are used only in pointwise proofs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Spectral.FunnelWaistBorel
open Set WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane MatrixGroups

local instance sourceFree (s : Waist) : IsCancelSMul (actualFunnelGroup s) ℍ :=
  twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)

def deckWordEquiv (s : Waist) : DeckGroup (actualFunnelGroup s)≃*FreeGroup Bool :=
  (deckEquiv (actualFunnelGroup s)).symm.trans (wordEquiv s).symm

theorem wordMatrix_deckWord (s : Waist) (δ : DeckGroup (actualFunnelGroup s)) :
    wordMatrix s.val (deckWordEquiv s δ)=
      (((deckEquiv (actualFunnelGroup s)).symm δ:actualFunnelGroup s):SL(2,ℝ)) := by
  have he : wordEquiv s (deckWordEquiv s δ)=(deckEquiv (actualFunnelGroup s)).symm δ :=
    (wordEquiv s).apply_symm_apply _
  exact (wordEquiv_val s (deckWordEquiv s δ)).symm.trans (congrArg Subtype.val he)

def wordClass (s : Waist) : Primitive (actualFunnelGroup s)→WordClass :=
  Quotient.lift (fun a : PrimitiveAxis (DeckGroup (actualFunnelGroup s)) univ =>
      ConjClasses.mk (deckWordEquiv s a.deck)) (by
    rintro a b ⟨c,hc⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      ((deckWordEquiv s).toMonoidHom.map_isConj (isConj_iff.mpr ⟨c,hc.symm⟩)))

theorem wordClass_classOf (s : Waist) (a : PrimitiveAxis (DeckGroup (actualFunnelGroup s)) univ) :
    wordClass s (classOf (actualFunnelGroup s) a)=ConjClasses.mk (deckWordEquiv s a.deck) := rfl

theorem wordClass_injective (s : Waist) : Function.Injective (wordClass s) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y hxy
  change ConjClasses.mk (deckWordEquiv s x.deck)=ConjClasses.mk (deckWordEquiv s y.deck) at hxy
  have hc := ConjClasses.mk_eq_mk_iff_isConj.mp hxy
  have hd : IsConj x.deck y.deck := by
    have h := (deckWordEquiv s).symm.toMonoidHom.map_isConj hc
    change IsConj ((deckWordEquiv s).symm ((deckWordEquiv s) x.deck))
      ((deckWordEquiv s).symm ((deckWordEquiv s) y.deck)) at h
    simpa only [MulEquiv.symm_apply_apply] using h
  obtain ⟨c,hc⟩ := isConj_iff.mp hd
  exact (class_eq_iff (actualFunnelGroup s) x y).mpr ⟨c,hc.symm⟩

theorem wordClass_active (s : Waist) (a : Primitive (actualFunnelGroup s)) :
    Active s.val (wordClass s a) := by
  refine Quotient.inductionOn a ?_
  intro u
  let x : FreeGroup Bool := deckWordEquiv s u.deck
  have hp : NoPower x :=
    (noPower_equiv_iff (deckWordEquiv s) u.deck).mpr u.primitive
  have hg := representedAxis_hyperbolic (actualFunnelGroup s) u
    ((deckEquiv (actualFunnelGroup s)).symm u.deck)
    ((deckEquiv (actualFunnelGroup s)).apply_symm_apply u.deck).symm
  have hx : 2 < |Matrix.trace (wordMatrix s.val x).val| :=
    (wordMatrix_deckWord s u.deck).symm ▸ hg
  have hc := classWord_mk_isConj x
  refine ⟨(noPower_isConj hc).mpr hp,?_⟩
  exact (wordTrace_isConj s.val hc).symm ▸ hx

theorem wordClass_length (s : Waist) (a : Primitive (actualFunnelGroup s)) :
    length (actualFunnelGroup s) a=classLength s.val (wordClass s a) := by
  refine Quotient.inductionOn a ?_
  intro u
  let x : FreeGroup Bool := deckWordEquiv s u.deck
  have hp : length (actualFunnelGroup s) (classOf (actualFunnelGroup s) u)=wordLength s.val x :=
    (length_classOf (actualFunnelGroup s) u).trans
      ((representedAxis_period_eq_traceLength (actualFunnelGroup s) u).trans
        (congrArg WP.Geometry.HyperbolicModel.Axial.Classification.traceLength
          (wordMatrix_deckWord s u.deck)).symm)
  exact hp.trans (wordLength_isConj s.val (classWord_mk_isConj x)).symm

def actualClass (s : Waist) (C : {C : WordClass // Active s.val C}) :
    Primitive (actualFunnelGroup s) :=
  classOf (actualFunnelGroup s)
    (primitiveAxis (actualFunnelGroup s) (wordEquiv s (classWord C.val))
      ((wordEquiv_val s (classWord C.val)).symm ▸ C.property.2)
      ((noPower_equiv_iff (wordEquiv s) (classWord C.val)).mpr C.property.1))

theorem wordClass_actualClass (s : Waist) (C : {C : WordClass // Active s.val C}) :
    wordClass s (actualClass s C)=C.val := by
  change ConjClasses.mk (deckWordEquiv s (deckEquiv (actualFunnelGroup s)
    (wordEquiv s (classWord C.val))))=C.val
  have he : deckWordEquiv s (deckEquiv (actualFunnelGroup s)
      (wordEquiv s (classWord C.val)))=classWord C.val := by
    change (wordEquiv s).symm ((deckEquiv (actualFunnelGroup s)).symm
      (deckEquiv (actualFunnelGroup s) (wordEquiv s (classWord C.val))))=classWord C.val
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  exact (congrArg ConjClasses.mk he).trans (classWord_class C.val)

def primitiveClassEquiv (s : Waist) :
    Primitive (actualFunnelGroup s)≃{C : WordClass // Active s.val C} where
  toFun a := ⟨wordClass s a,wordClass_active s a⟩
  invFun C := actualClass s C
  left_inv a := wordClass_injective s
    (wordClass_actualClass s ⟨wordClass s a,wordClass_active s a⟩)
  right_inv C := Subtype.ext (wordClass_actualClass s C)

theorem primitiveClassEquiv_length (s : Waist) (C : {C : WordClass // Active s.val C}) :
    length (actualFunnelGroup s) ((primitiveClassEquiv s).symm C)=classLength s.val C.val :=
  (wordClass_length s (actualClass s C)).trans (congrArg (classLength s.val) (wordClass_actualClass s C))

end WP.V5.Spectral.FunnelWaistBorel
