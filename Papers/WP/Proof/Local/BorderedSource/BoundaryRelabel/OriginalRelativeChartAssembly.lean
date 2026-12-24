import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.Ring

/-! Relative coordinate changes along one genuine waist can be
assembled with untouched coordinates and normalized along the new twist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory

namespace WP.V5.BoundaryRelabelProposal

section Pullback
variable {S B T U : Type*}
  [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace U]

/-- A base-preserving joint chart change pulls back to the exact
external lengths read from the ambient spectator and boundary lengths. -/
def relativeChartAlongBase (f : S → B) (hf : Measurable f)
    (H : B × T ≃ᵐ B × U) (hH : ∀ b t, (H (b,t)).1 = b) :
    S × T ≃ᵐ S × U where
  toFun p := (p.1,(H (f p.1,p.2)).2)
  invFun p := (p.1,(H.symm (f p.1,p.2)).2)
  left_inv p := by
    dsimp only
    have h := H.symm_apply_apply (f p.1,p.2)
    rw [show (f p.1,(H (f p.1,p.2)).2) = H (f p.1,p.2) from
      Prod.ext (hH _ _).symm rfl]
    exact Prod.ext rfl (congrArg (fun z : B × T => z.2) h)
  right_inv p := by
    dsimp only
    have h := H.apply_symm_apply (f p.1,p.2)
    have h₀ := hH (H.symm (f p.1,p.2)).1 (H.symm (f p.1,p.2)).2
    rw [Prod.mk.eta,h] at h₀
    rw [show (f p.1,(H.symm (f p.1,p.2)).2) = H.symm (f p.1,p.2) from
      Prod.ext h₀ rfl]
    exact Prod.ext rfl (congrArg (fun z : B × U => z.2) h)
  measurable_toFun := measurable_fst.prodMk
    ((H.measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd)).snd)
  measurable_invFun := measurable_fst.prodMk
    ((H.symm.measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd)).snd)

theorem relativeChartAlongBase_apply (f : S → B) (hf : Measurable f)
    (H : B × T ≃ᵐ B × U) (hH : ∀ b t, (H (b,t)).1 = b) (p : S × T) :
    relativeChartAlongBase f hf H hH p = (p.1,(H (f p.1,p.2)).2) := rfl

end Pullback

section Twist
variable {X B T : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace T]
  (C : X ≃ᵐ (B × ℝ) × T) (twist : X → ℝ → X)
  (hMeasurable : Measurable fun p : X × ℝ => twist p.1 p.2)
  (hZero : ∀ x, twist x 0 = x)
  (hAdd : ∀ x t u, twist (twist x t) u = twist x (t+u))
  (hBase : ∀ x t, (C (twist x t)).1 = ((C x).1.1,(C x).1.2+t))

/-- Obtain a measurable zero-phase section for the new physical twist,
then use its original spectator parameters to form the full new chart. -/
def normalizeRelativeTwistChart : X ≃ᵐ (B × ℝ) × T where
  toFun x := ((C x).1,(C (twist x (-(C x).1.2))).2)
  invFun p := twist (C.symm ((p.1.1,0),p.2)) p.1.2
  left_inv x := by
    dsimp only
    have h := hBase x (-(C x).1.2)
    rw [add_neg_cancel] at h
    rw [show (((C x).1.1,0),(C (twist x (-(C x).1.2))).2) =
      C (twist x (-(C x).1.2)) from Prod.ext h.symm rfl,
      C.symm_apply_apply,hAdd,neg_add_cancel,hZero]
  right_inv p := by
    let x := C.symm ((p.1.1,0),p.2)
    have hx : C x = ((p.1.1,0),p.2) := C.apply_symm_apply _
    have h := hBase x p.1.2
    rw [hx,zero_add] at h
    have hphase : (C (twist x p.1.2)).1.2 = p.1.2 := congrArg Prod.snd h
    change ((C (twist x p.1.2)).1,
      (C (twist (twist x p.1.2) (-(C (twist x p.1.2)).1.2))).2) = p
    rw [hphase,hAdd,add_neg_cancel,hZero,hx]
    exact Prod.ext (h.trans (Prod.eta p.1)) rfl
  measurable_toFun := C.measurable.fst.prodMk
    ((C.measurable.comp (hMeasurable.comp (measurable_id.prodMk C.measurable.fst.snd.neg))).snd)
  measurable_invFun := hMeasurable.comp
    ((C.symm.measurable.comp ((measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd)).prodMk
      measurable_fst.snd)

theorem normalizeRelativeTwistChart_apply (x : X) :
    normalizeRelativeTwistChart C twist hMeasurable hZero hAdd hBase x =
      ((C x).1,(C (twist x (-(C x).1.2))).2) := rfl

/-- The exact marked time changes only the new waist's real coordinate. -/
theorem normalizeRelativeTwistChart_waist (x : X) (t : ℝ) :
    let F := normalizeRelativeTwistChart C twist hMeasurable hZero hAdd hBase
    F (twist x t) = (((F x).1.1,(F x).1.2+t),(F x).2) := by
  dsimp only
  rw [normalizeRelativeTwistChart_apply,normalizeRelativeTwistChart_apply,hBase,hAdd]
  have h : t + -((C x).1.2 + t) = -(C x).1.2 := by ring
  rw [h]

/-- A common spectator twist still changes precisely its own old
spectator coordinate after normalizing the new waist. -/
theorem normalizeRelativeTwistChart_spectator (move : X → X) (shift : T → T)
    (hComm : ∀ x t, twist (move x) t = move (twist x t))
    (hMove : ∀ x, C (move x) = ((C x).1,shift ((C x).2))) (x : X) :
    let F := normalizeRelativeTwistChart C twist hMeasurable hZero hAdd hBase
    F (move x) = ((F x).1,shift (F x).2) := by
  dsimp only
  rw [normalizeRelativeTwistChart_apply,normalizeRelativeTwistChart_apply,hMove x,hComm,hMove]

end Twist

#print axioms relativeChartAlongBase
#print axioms relativeChartAlongBase_apply
#print axioms normalizeRelativeTwistChart
#print axioms normalizeRelativeTwistChart_apply
#print axioms normalizeRelativeTwistChart_waist
#print axioms normalizeRelativeTwistChart_spectator

end WP.V5.BoundaryRelabelProposal
