import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLDeck
import Papers.WP.Proof.Spectral.Funnel.IntrinsicConjugate.EquivariantPrimitiveAxis

/-! ALL primitive axes of the complete literal SL quotient lie in its
actual core. This proves reverse domain membership for the native CORE;
no false complete_domain=univ assumption is made for a bordered surface. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.BasedCarrier WP.V5.Spectral.IntrinsicConjugateProof
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Set
open scoped UpperHalfPlane MatrixGroups

lemma SL_axis_in_actual_core (Lambda : SurfaceGroup) (l : SL2Lift Lambda.val.group)
    (a : PrimitiveAxis (DeckGroup l.group) univ) (t : ℝ) :
    a.axis t∈CoreCover.coreDomain Lambda.val.group := by
  have hm:=a.deck.property
  change ∃ g : l.group,deckAction l.group g=a.deck.val at hm
  obtain ⟨g,hg⟩:=hm
  have ht (v : ℝ) : (l.equivalence g : PSL2) • a.axis v=a.axis (v+a.period) := by
    rw [lift_action Lambda.val.group l g]
    change deckAction l.group g (a.axis v)=_
    rw [hg]
    exact a.translates v
  apply CoreCover.axisSet_subset_core Lambda.val.group (l.equivalence g) (l.equivalence g).property
    ⟨a.axis,a.isometry,a.period,a.period_pos,ht⟩
  rw [axisSet_eq_range _ a.axis a.isometry a.period a.period_pos ht]
  exact mem_range_self t

variable {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group)

def nativeAxisToSL (a : PrimitiveAxis S.Γ S.domain) : PrimitiveAxis (DeckGroup l.group) univ :=
  transportAxis (nativeSLDeckEquiv CS C hC l) (nativeSLPlane CS C)
    (nativeSL_deck_action CS C hC l) (fun _ _=>mem_univ _) a

def SLaxisToNative (a : PrimitiveAxis (DeckGroup l.group) univ) : PrimitiveAxis S.Γ S.domain where
  deck := (nativeSLDeckEquiv CS C hC l).symm a.deck
  axis := (nativeSLPlane CS C).symm ∘ a.axis
  isometry := (nativeSLPlane CS C).symm.isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := (inverse_action (nativeSLDeckEquiv CS C hC l) (nativeSLPlane CS C)
    (nativeSL_deck_action CS C hC l) a.deck (a.axis t)).trans
      (congrArg (nativeSLPlane CS C).symm (a.translates t))
  in_domain t := inverse_domain (nativeSLPlane CS C) (nativeSL_domain CS C hC)
    (a.axis t) (SL_axis_in_actual_core Lambda l a t)
  primitive := primitiveElement_map (nativeSLDeckEquiv CS C hC l).symm a.primitive

@[simp] lemma nativeAxisToSL_deck (a : PrimitiveAxis S.Γ S.domain) :
    (nativeAxisToSL CS C hC l a).deck=nativeSLDeckEquiv CS C hC l a.deck := rfl

@[simp] lemma SLaxisToNative_deck (a : PrimitiveAxis (DeckGroup l.group) univ) :
    (SLaxisToNative CS C hC l a).deck=(nativeSLDeckEquiv CS C hC l).symm a.deck := rfl

end WP.V5.Spectral.NativeSLPrimitiveProof
