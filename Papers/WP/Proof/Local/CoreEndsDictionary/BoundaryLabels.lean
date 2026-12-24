import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryCount

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))

/-- Exact original physical component labels, not an arbitrary equal-cardinality map. -/
def nativeBoundaryComponentEquiv {k : ℕ} (B : BoundarySystem Gamma k) :
    ConnectedComponents (boundary l.group (CoreCover.coreDomain Gamma.val.group)) ≃ Fin k :=
  (componentEquiv (coreBoundaryHomeomorph Gamma l)).trans B.componentIndex.symm

variable [IsCancelSMul l.group ℍ]

/-- The inverse physical primitive-axis bridge for the SAME coherent lift. -/
def axisToNative (r : PSLAxis Gamma) : PrimitiveAxis (DeckGroup l.group) univ where
  deck := (axisDeckEquiv Gamma l).symm r.deck
  axis := r.axis
  isometry := r.isometry
  period := r.period
  period_pos := r.period_pos
  in_domain _ := mem_univ _
  translates t := by
    change (deckEquiv l.group (l.equivalence.symm r.deck)).val (r.axis t) = _
    rw [deckEquiv_apply]
    rw [←lift_action (Deck Gamma) l (l.equivalence.symm r.deck)]
    simpa only [MulEquiv.apply_symm_apply] using r.translates t
  primitive b m hm hb := by
    apply r.primitive (axisDeckEquiv Gamma l b) m hm
    simpa only [map_pow,MulEquiv.apply_symm_apply] using congrArg (axisDeckEquiv Gamma l) hb

variable [DiscreteTopology l.group]

/-- Actual native primitive boundary class corresponding to each physical
PSL boundary label, preserving its original full axis/period/action. -/
def nativeBoundaryPrimitive {k : ℕ} (B : BoundarySystem Gamma k) (i : Fin k) :
    BoundaryPrimitiveClass l.group (CoreCover.coreDomain Gamma.val.group) := by
  refine ⟨Classes.classOf l.group (axisToNative Gamma l (B.axis i)),?_⟩
  rw [Classes.trace_classOf]
  rintro _ ⟨z,hz,rfl⟩
  rw [←mem_preimage,preimage_frontier l.group _ (core_invariant_sl Gamma l)]
  exact B.frontier i hz

omit [DiscreteTopology l.group] in
lemma nativeBoundaryPrimitive_component {k : ℕ} (B : BoundarySystem Gamma k)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group)) (i : Fin k) :
    componentEquiv (coreBoundaryHomeomorph Gamma l)
      (boundaryClassComponent l.group (CoreCover.coreDomain Gamma.val.group)
        (core_invariant_sl Gamma l) (CoreCover.coreDomain_closed Gamma.val.group)
        (nativeBoundaryPrimitive Gamma l B i)) = B.componentIndex i := by
  let c := nativeBoundaryPrimitive Gamma l B i
  let p := boundaryClassPoint l.group (CoreCover.coreDomain Gamma.val.group)
    (core_invariant_sl Gamma l) (CoreCover.coreDomain_closed Gamma.val.group) c
  have hp : p.val.val ∈ Classes.trace l.group c.val := by
    change p ∈ {q : boundary l.group (CoreCover.coreDomain Gamma.val.group) |
      q.val.val ∈ Classes.trace l.group c.val}
    rw [boundaryClassTrace_component l.group _ (core_invariant_sl Gamma l)
      (CoreCover.coreDomain_closed Gamma.val.group) hgeo]
    exact mem_connectedComponent
  have ht : (coreBoundaryHomeomorph Gamma l p).val ∈ pslAxisTrace Gamma (B.axis i) := by
    change p.val.val ∈ Classes.trace l.group (Classes.classOf l.group (axisToNative Gamma l (B.axis i))) at hp
    rw [Classes.trace_classOf] at hp
    obtain ⟨z,hz,he⟩ := hp
    refine ⟨z,hz,?_⟩
    change projection Gamma z=quotientHomeomorph Gamma l p.val.val
    rw [←he,quotientHomeomorph_projection]
  exact (B.trace_component i (coreBoundaryHomeomorph Gamma l p)).mp ht

omit [DiscreteTopology l.group] in
lemma nativeBoundaryPrimitive_injective {k : ℕ} (B : BoundarySystem Gamma k)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group)) :
    Function.Injective (nativeBoundaryPrimitive Gamma l B) := by
  intro i j he
  apply B.componentIndex.injective
  rw [←nativeBoundaryPrimitive_component Gamma l B hgeo i,
    ←nativeBoundaryPrimitive_component Gamma l B hgeo j,he]

lemma nativeBoundaryPrimitive_surjective {k : ℕ} (B : BoundarySystem Gamma k)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group)) :
    Function.Surjective (nativeBoundaryPrimitive Gamma l B) := by
  intro c
  let e := componentEquiv (coreBoundaryHomeomorph Gamma l)
  let Cc := boundaryClassComponent l.group (CoreCover.coreDomain Gamma.val.group)
    (core_invariant_sl Gamma l) (CoreCover.coreDomain_closed Gamma.val.group) c
  let i := B.componentIndex.symm (e Cc)
  refine ⟨i,?_⟩
  apply boundaryClassComponent_injective l.group _ (core_invariant_sl Gamma l)
    (CoreCover.coreDomain_closed Gamma.val.group) hgeo
  apply e.injective
  rw [nativeBoundaryPrimitive_component Gamma l B hgeo]
  exact B.componentIndex.apply_symm_apply (e Cc)

/-- COMPLETE formal boundary labels identify the actual native unoriented
primitive boundary classes, beyond agreement of scalar length or cardinality. -/
def nativeBoundaryPrimitiveEquiv {k : ℕ} (B : BoundarySystem Gamma k)
    (hgeo : LocallyGeodesicBoundary (CoreCover.coreDomain Gamma.val.group)) :
    Fin k ≃ BoundaryPrimitiveClass l.group (CoreCover.coreDomain Gamma.val.group) :=
  Equiv.ofBijective (nativeBoundaryPrimitive Gamma l B)
    ⟨nativeBoundaryPrimitive_injective Gamma l B hgeo,nativeBoundaryPrimitive_surjective Gamma l B hgeo⟩

omit [DiscreteTopology l.group] in
lemma nativeBoundaryPrimitive_length {k : ℕ} (B : BoundarySystem Gamma k) (i : Fin k) :
    Classes.length l.group (nativeBoundaryPrimitive Gamma l B i).val=B.lengths i := by
  change Classes.length l.group (Classes.classOf l.group (axisToNative Gamma l (B.axis i)))=B.lengths i
  rw [Classes.length_classOf]
  rfl

omit [DiscreteTopology l.group] in
lemma nativeBoundaryPrimitive_trace {k : ℕ} (B : BoundarySystem Gamma k) (i : Fin k) :
    quotientHomeomorph Gamma l '' Classes.trace l.group (nativeBoundaryPrimitive Gamma l B i).val =
      pslAxisTrace Gamma (B.axis i) := by
  change quotientHomeomorph Gamma l '' Classes.trace l.group
    (Classes.classOf l.group (axisToNative Gamma l (B.axis i))) = _
  rw [Classes.trace_classOf,Set.image_image]
  rfl

end WP.V5.Local.CoreEndsDictionary
