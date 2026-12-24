import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledComplementLaw
import Papers.WP.Proof.Local.NativeCoreDeck.Generic

/-! A physical FN axis gives exactly the original deck class of its decorated waist. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z


open WP.V5.Local.WordMinimum

theorem physical_window_same_deck (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
    (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (a : Fin r → PSLAxis (sourceGroup B.surface hReg))
    {W : ℝ} (ω : Window B r W)
    (h : nativeTuple B hc l ω = prescribedNativeTuple (sourceGroup B.surface hReg) l a)
    (i : Fin r) :
    SameBoundaryDeckClass B.surface (B.curves.representative (ω.val i)).deck.val
      ((a i).deck : PSL2) := by
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let b := nativePrimitiveAxis (sourceGroup B.surface hReg) l (a i)
  let c := axisToSource B.surface hc l b
  let f := primitiveEquiv B.surface hc B.curves l
  have he : f (ω.val i) = Classes.classOf l.group b := congrFun h i
  have hr : B.curves.classOf c = ω.val i :=
    (congrArg f.symm he.symm).trans (f.symm_apply_apply _)
  have hc' : c.deck.val = pslToIsometryHom ((a i).deck : PSL2) := by
    change deckAction l.group (l.equivalence.symm (a i).deck) = _
    rw [← NativeCoreDeck.lifted_deck_isometry]
    exact congrArg pslToIsometryHom (congrArg Subtype.val (l.equivalence.apply_symm_apply _))
  have hrel := (B.curves.class_eq_iff c (B.curves.representative (ω.val i))).mp
    (hr.trans (B.curves.class_representative _).symm)
  obtain ⟨d,hd|hd⟩ := hrel
  · refine ⟨d,Or.inl ?_⟩
    rw [hd,←hc']
    rfl
  · refine ⟨d,Or.inr ?_⟩
    rw [hd,map_inv,←hc']
    rfl

end WP.V5.Stage1.LiteralCutTransplant
