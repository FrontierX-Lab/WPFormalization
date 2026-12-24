import Papers.WP.Proof.Local.PositiveTupleSplit.Sets

/-! Positive-order nonannular tuples, expressed by the original elementary
group/curve predicates. No selected supporting completion occurs in DATA.
The comparison below proves agreement with EVERY actual supporting family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.OuterSigned
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

def nonannularEvent (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface) (j:ℕ) : Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | 0<j ∧ a∉parabolicTupleSubset B h j ∧ a∉simpleCyclicTupleSubset B hc h j}

theorem nonannularEvent_eq_physical (B:BorderedGeometry.{u,v})
    (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
    (SP:SupportingPieceClassics B hc) (j:ℕ) (hj:0<j) :
    nonannularEvent B hc h j=nonannularPrimitiveTupleSubset B hc h SP j := by
  ext a
  obtain ⟨_hps,hpn,hsn⟩:=support_subsets_disjoint B hc h SP j
  constructor
  · rintro ⟨_hj,hp,hs⟩
    rcases primitive_tuple_three_supports B hc h hj a SP with hpa | hsa | hn
    · exact False.elim (hp hpa)
    · exact False.elim (hs hsa)
    · exact hn
  · intro hn
    exact ⟨hj,fun hp=>Set.disjoint_left.mp hpn hp hn,
      fun hs=>Set.disjoint_left.mp hsn hs hn⟩

theorem nonannularEvent_invariant (B:BorderedGeometry.{u,v})
    (hc:B.surface.domain=univ) (h:DeckRegularity B.surface) (j:ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (nonannularEvent B hc h j) := by
  intro g a
  change (0<j ∧ conjugateTuple _ j g a∉parabolicTupleSubset B h j ∧
      conjugateTuple _ j g a∉simpleCyclicTupleSubset B hc h j) ↔
    (0<j ∧ a∉parabolicTupleSubset B h j ∧ a∉simpleCyclicTupleSubset B hc h j)
  rw [parabolicTupleSubset_invariant B h j g a,simpleCyclicTupleSubset_invariant B hc h j g a]

@[simp] theorem nonannularEvent_zero (B:BorderedGeometry.{u,v})
    (hc:B.surface.domain=univ) (h:DeckRegularity B.surface) :
    nonannularEvent B hc h 0=∅ := by
  ext a
  simp [nonannularEvent]

end WP.V5.OuterSigned
