import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration

/-! The normal source supplies an actual marked point of EVERY true native
cut. Finite generation is derived from its SAME represented image, rather
than inserted as an additional result hypothesis for later cusp arguments. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.FiniteCutCusp
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open IntrinsicBoundary OriginalBD WP.Geometry.HyperbolicCusps

/-- All physical finite cuts and all actual base chambers. The SAME source
reference before all tests gives actual effective PSL finite generation. -/
theorem actual_cut_PSL_finite_type
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    (WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z).val.group.FG ∧
      ¬IsCyclic (Deck (WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z)) := by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  let Q:=borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
  let st:WP.Stable Q.genus (Q.cusps+Q.boundaries):=by
    have hst:=geometric_stability l.group F z hz (source_lift_finite_area B.surface hc l) hs hd
    change 2<2*Q.genus+(Q.cusps+Q.boundaries)
    simpa only [Q,OriginalBD.borderedGeometry,Nat.add_assoc] using hst
  let S:=W0.typeData Q.genus (Q.cusps+Q.boundaries) st
  let : Finite (ParabolicCuspClass (pieceGroup l.group F z)):=
    finite_finiteCutCuspClasses l.group F z hz (source_lift_finite_area B.surface hc l)
  let :=Fintype.ofFinite (ParabolicCuspClass (pieceGroup l.group F z))
  let beta:Fin Q.cusps≃ParabolicCuspClass (pieceGroup l.group F z):=
    (Fintype.equivFinOfCardEq (α:=ParabolicCuspClass (pieceGroup l.group F z))
      (n:=Q.cusps) (by exact Nat.card_eq_fintype_card.symm)).symm
  let L:=Fin.append (fun _:Fin Q.cusps=>(0:ℝ)) (nativeBoundary B hc h l F hs hd z hz).lengths
  obtain ⟨_M,rho,_C,_hRep,hImage⟩:=exists_native_labelled_marked_point B hc h l F hs hd z hz beta
    S.reference S.referencePeripheral S.pants (Equiv.refl _) L (by rfl)
  have hType:=WP.V5.SignedWPPointGap.image_finite_type_of_reference S
    (WP.V5.Local.WeilPetersson.Classical.reference_pants_finite_type S) L rho
  exact hImage ▸ hType

theorem actual_cut_PSL_group_fg
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    (WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z).val.group.FG :=
  (actual_cut_PSL_finite_type W0 B hc h l F hs hd z hz).1

/-- The inherited SL group is the literal original pieceGroup, through the
already constructed coherent component lift, so no spin/cusp choice is changed. -/
theorem actual_cut_SL_group_fg
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) : (pieceGroup l.group F z).FG := by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  let Gamma:=WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z
  have hfg:Gamma.val.group.FG:=actual_cut_PSL_group_fg W0 B hc h l F hs hd z hz
  let : Group.FG (Deck Gamma):=(Group.fg_iff_subgroup_fg _).mpr hfg
  let lH:=componentLift B h l F z
  let : Group.FG lH.group:=Group.fg_of_surjective (f:=lH.equivalence.symm.toMonoidHom) lH.equivalence.symm.surjective
  change lH.group.FG
  exact (Group.fg_iff_subgroup_fg lH.group).mp inferInstance

theorem actual_cut_SL_group_noncyclic
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (B:BorderedGeometry.{uB,vB}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface))
    (F:Finset (Classes.Primitive l.group))
    (hs:let :=source_lift_free B.surface l
      ∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
        (Ico 0 (Classes.length l.group a)))
    (hd:let :=source_lift_free B.surface l
      ∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z:ℍ) (hz:z∈cutOpen l.group F) :
    ¬IsCyclic (pieceGroup l.group F z) := by
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  let Gamma:=WP.V5.ActualCutFibre.cutSurface (sourceGroup B.surface h) l F z
  have hnc:¬IsCyclic (Deck Gamma):=(actual_cut_PSL_finite_type W0 B hc h l F hs hd z hz).2
  intro hcyc
  let lH:=componentLift B h l F z
  let : IsCyclic lH.group:=by change IsCyclic (pieceGroup l.group F z);exact hcyc
  exact hnc (isCyclic_of_surjective lH.equivalence lH.equivalence.surjective)

end WP.V5.FiniteCutCusp
