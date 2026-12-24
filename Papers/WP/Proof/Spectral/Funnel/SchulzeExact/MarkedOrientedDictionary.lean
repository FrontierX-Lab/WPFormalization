import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPrimitiveStability
import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Fibers

/-! Complete ORIGINAL oriented primitive catalogue at every nonnegative waist,
identified with the active part of ONE fixed countable conjugacy quotient.
All class choices are used only in pointwise proofs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Spectral.SchulzeExact
open Set WP.External.HyperbolicPacking
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive
open scoped UpperHalfPlane MatrixGroups NNReal

local instance sourceFree (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

def deckWordEquiv (s : ℝ≥0) : DeckGroup (sourceGroup s)≃*FreeGroup Bool :=
  (deckEquiv (sourceGroup s)).symm.trans (originalWordEquiv s).symm

theorem wordMatrix_deckWord (s : ℝ≥0) (δ : DeckGroup (sourceGroup s)) :
    wordMatrix (s : ℝ) (deckWordEquiv s δ)=
      (((deckEquiv (sourceGroup s)).symm δ:sourceGroup s):SL(2,ℝ)) := by
  have he : originalWordEquiv s (deckWordEquiv s δ)=(deckEquiv (sourceGroup s)).symm δ :=
    (originalWordEquiv s).apply_symm_apply _
  exact (originalWordEquiv_val s (deckWordEquiv s δ)).symm.trans (congrArg Subtype.val he)

def wordClass (s : ℝ≥0) : Primitive (sourceGroup s)→WordClass :=
  Quotient.lift (fun a : PrimitiveAxis (DeckGroup (sourceGroup s)) univ =>
      ConjClasses.mk (deckWordEquiv s a.deck)) (by
    rintro a b ⟨c,hc⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      ((deckWordEquiv s).toMonoidHom.map_isConj (isConj_iff.mpr ⟨c,hc.symm⟩)))

theorem wordClass_classOf (s : ℝ≥0) (a : PrimitiveAxis (DeckGroup (sourceGroup s)) univ) :
    wordClass s (classOf (sourceGroup s) a)=ConjClasses.mk (deckWordEquiv s a.deck) := rfl

theorem wordClass_injective (s : ℝ≥0) : Function.Injective (wordClass s) := by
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
  exact (class_eq_iff (sourceGroup s) x y).mpr ⟨c,hc.symm⟩

theorem wordClass_active (s : ℝ≥0) (a : Primitive (sourceGroup s)) :
    Active (s : ℝ) (wordClass s a) := by
  refine Quotient.inductionOn a ?_
  intro u
  let x : FreeGroup Bool := deckWordEquiv s u.deck
  have hp : NoPower x :=
    (noPower_equiv_iff (deckWordEquiv s) u.deck).mpr u.primitive
  have hg := representedAxis_hyperbolic (sourceGroup s) u
    ((deckEquiv (sourceGroup s)).symm u.deck)
    ((deckEquiv (sourceGroup s)).apply_symm_apply u.deck).symm
  have hx : 2 < |Matrix.trace (wordMatrix (s : ℝ) x).val| :=
    (wordMatrix_deckWord s u.deck).symm ▸ hg
  have hc := classWord_mk_isConj x
  refine ⟨(noPower_isConj hc).mpr hp,?_⟩
  exact (wordTrace_isConj (s : ℝ) hc).symm ▸ hx

theorem wordClass_length (s : ℝ≥0) (a : Primitive (sourceGroup s)) :
    length (sourceGroup s) a=classLength (s : ℝ) (wordClass s a) := by
  refine Quotient.inductionOn a ?_
  intro u
  let x : FreeGroup Bool := deckWordEquiv s u.deck
  have hp : length (sourceGroup s) (classOf (sourceGroup s) u)=wordLength (s : ℝ) x :=
    (length_classOf (sourceGroup s) u).trans
      ((representedAxis_period_eq_traceLength (sourceGroup s) u).trans
        (congrArg WP.Geometry.HyperbolicModel.Axial.Classification.traceLength
          (wordMatrix_deckWord s u.deck)).symm)
  exact hp.trans (wordLength_isConj (s : ℝ) (classWord_mk_isConj x)).symm

def actualClass (s : ℝ≥0) (C : {C : WordClass // Active (s : ℝ) C}) :
    Primitive (sourceGroup s) :=
  classOf (sourceGroup s)
    (primitiveAxis (sourceGroup s) (originalWordEquiv s (classWord C.val))
      ((originalWordEquiv_val s (classWord C.val)).symm ▸ C.property.2)
      ((noPower_equiv_iff (originalWordEquiv s) (classWord C.val)).mpr C.property.1))

theorem wordClass_actualClass (s : ℝ≥0) (C : {C : WordClass // Active (s : ℝ) C}) :
    wordClass s (actualClass s C)=C.val := by
  change ConjClasses.mk (deckWordEquiv s (deckEquiv (sourceGroup s)
    (originalWordEquiv s (classWord C.val))))=C.val
  have he : deckWordEquiv s (deckEquiv (sourceGroup s)
      (originalWordEquiv s (classWord C.val)))=classWord C.val := by
    change (originalWordEquiv s).symm ((deckEquiv (sourceGroup s)).symm
      (deckEquiv (sourceGroup s) (originalWordEquiv s (classWord C.val))))=classWord C.val
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]
  exact (congrArg ConjClasses.mk he).trans (classWord_class C.val)

def primitiveClassEquiv (s : ℝ≥0) :
    Primitive (sourceGroup s)≃{C : WordClass // Active (s : ℝ) C} where
  toFun a := ⟨wordClass s a,wordClass_active s a⟩
  invFun C := actualClass s C
  left_inv a := wordClass_injective s
    (wordClass_actualClass s ⟨wordClass s a,wordClass_active s a⟩)
  right_inv C := Subtype.ext (wordClass_actualClass s C)

theorem primitiveClassEquiv_length (s : ℝ≥0) (C : {C : WordClass // Active (s : ℝ) C}) :
    length (sourceGroup s) ((primitiveClassEquiv s).symm C)=classLength (s : ℝ) C.val :=
  (wordClass_length s (actualClass s C)).trans (congrArg (classLength (s : ℝ)) (wordClass_actualClass s C))

end WP.V5.Spectral.SchulzeExact
