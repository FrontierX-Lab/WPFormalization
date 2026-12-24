import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarBorelWords
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderCampbell

/-! Return to the original primitive for every choice of coherent lift. -/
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



open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open private nativeAxialAxis from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsClassCount

theorem star_axial_primitive {Γ : SurfaceGroup} (a : PSLAxis Γ) :
    IsPrimitiveIn Γ.val.group (a.deck : PSL2) ∧ IsAxial (a.deck : PSL2) := by
  have hA : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  exact ⟨⟨a.deck.property,axial_ne_one hA,fun b hb n hn h =>
    a.primitive ⟨b,hb⟩ n hn (Subtype.ext h)⟩,hA⟩

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} (AC : AmbientCurveCompatibility A T)
  {g n : ℕ} (hs : Stable g n) (X : G.Moduli g n (fun _ => 0))
  (B : SourceBundle A AC.complete_domain) (l : SL2Lift (sourceDeck (A.model g n X).surface))

theorem star_original_curve_of_native (a : NativeAxialPrimitive (B.group g n hs X))
    (γ : (A.model g n X).curves.Primitive)
    (h : SameBoundaryDeckClass (A.model g n X).surface
      ((A.model g n X).curves.representative γ).deck.val a.val) :
    originalCurveOfNative AC hs X B l a = (A.primitiveEquiv g n X).symm γ := by
  let V := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete V.surface l
  let _ := source_lift_free V.surface l
  let b := nativeAxialAxis (B.group g n hs X) l a
  let c := axisToSource V.surface hc l b
  let f := primitiveEquiv V.surface hc V.curves l
  have he : c.deck.val = pslToIsometryHom a.val := by
    let d : sourceDeck V.surface := ⟨a.val,a.property.1.1⟩
    change deckAction l.group (l.equivalence.symm d) = _
    rw [← NativeCoreDeck.lifted_deck_isometry]
    exact congrArg pslToIsometryHom (congrArg Subtype.val (l.equivalence.apply_symm_apply _))
  have hr : V.curves.classOf c = γ := by
    refine ((V.curves.class_eq_iff c (V.curves.representative γ)).mpr ?_).trans
      (V.curves.class_representative _)
    obtain ⟨d,hd|hd⟩ := h
    · refine ⟨d,Or.inl (Subtype.ext ?_)⟩
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,he] using hd
    · refine ⟨d,Or.inr (Subtype.ext ?_)⟩
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,he,map_inv] using hd
  have hclass : f.symm (nativeAxialClass (B.group g n hs X) l a) = γ := hr
  apply (A.primitiveEquiv g n X).injective
  rw [Equiv.apply_symm_apply]
  apply f.injective
  exact (originalCurveOfNative_cut_class AC hs X B l a).trans
    ((f.apply_symm_apply _).symm.trans (congrArg f hclass))

end WP.V5.Stage1.LiteralCutTransplant
