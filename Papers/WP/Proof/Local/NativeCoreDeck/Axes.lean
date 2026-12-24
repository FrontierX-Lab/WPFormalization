import Papers.WP.Proof.Local.NativeCoreDeck.Reference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking

/-- The actual axis comparison needs only that THIS axis is inside the true
source domain. Completeness/domain=univ is not inserted for a finite core. -/
def axisToSourceOnDomain (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (a : PSLAxis (sourceGroup S h)) (hIn : ∀ t, a.axis t ∈ S.domain) :
    PrimitiveAxis S.Γ S.domain where
  deck := sourceDeckEquiv S a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates := a.translates
  in_domain := hIn
  primitive b m hm hb := by
    apply a.primitive ((sourceDeckEquiv S).symm b) m hm
    calc
      ((sourceDeckEquiv S).symm b)^m=(sourceDeckEquiv S).symm (b^m) := (map_pow _ _ _).symm
      _=(sourceDeckEquiv S).symm (sourceDeckEquiv S a.deck) := congrArg (sourceDeckEquiv S).symm hb
      _=a.deck := MulEquiv.symm_apply_apply _ _

/-- Every actual positive-period axis of the deck subgroup lies in its
literal Nielsen hull. This follows from the proved core definition, not an
additional classical or tuple-support assumption. -/
theorem core_axis_in_domain (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (a : PSLAxis (sourceGroup S h)) : ∀ t, a.axis t ∈ S.domain := by
  intro t
  rw [hCore]
  have ha : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  apply CoreCover.axisSet_subset_core (sourceDeck S) (a.deck : PSL2) a.deck.property ha
  rw [axisSet_eq_range _ a.axis a.isometry a.period a.period_pos a.translates]
  exact mem_range_self t

/-- Completeness of the primitive CLOSED-geodesic catalogue on a genuine
finite core, for the SAME effective group whose complete frame quotient may
have funnels. Parabolics remain separate actual group elements. -/
theorem core_sourceCurveAxis_complete (S : QuotientSurface.{u})
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
    (a : PSLAxis (sourceGroup S h)) :
    ∃ gamma : C.Primitive,
      pslConjugateOrInverse (sourceCurveAxis S C h gamma).deck a.deck ∧
      C.length gamma=a.period ∧
      S.project '' range (C.representative gamma).axis=S.project '' range a.axis := by
  let b := axisToSourceOnDomain S h a (core_axis_in_domain S h hCore a)
  refine ⟨C.classOf b,?_,C.period_class b,C.trace_class b⟩
  apply (conjugacy_transport S h _ _).mpr
  change conjugateOrInverse
    (sourceDeckEquiv S ((sourceDeckEquiv S).symm (C.representative (C.classOf b)).deck))
    (sourceDeckEquiv S a.deck)
  rw [MulEquiv.apply_symm_apply]
  exact (C.class_eq_iff (C.representative (C.classOf b)) b).mp (C.class_representative _)

end WP.V5.Local.NativeCoreDeck
