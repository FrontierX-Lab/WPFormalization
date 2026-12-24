import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.InteriorProjection

/-! Transport of an internal common-boundary cut of the closed intrinsic
piece to the original surface, retaining its side sets and lengths. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set _root_.Topology WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.CommonBoundary WP.Critical.PantsCluster
open scoped BigOperators

universe u v w

variable {B : BorderedGeometry.{u, w}} (Q : IntrinsicPiece B) {m : ℕ}
  (γ : Fin m → Q.model.curves.Primitive)

def internalPruningComplement : Set Q.model.surface.Point :=
  {p | ∀ e, p ∉ Q.model.curves.trace (γ e)}

def internalPruningComponent (c : ConnectedComponents (internalPruningComplement Q γ)) :
    Set (internalPruningComplement Q γ) :=
  {p | ConnectedComponents.mk p = c}

/-- The side contains all its original boundary points belonging to this
component of the intrinsic complement. -/
def internalPruningSide (c : ConnectedComponents (internalPruningComplement Q γ)) :
    Set Q.model.surface.Point :=
  Subtype.val '' internalPruningComponent Q γ c

private theorem internalPruningComponent_connected_closed
    (c : ConnectedComponents (internalPruningComplement Q γ)) :
    IsConnected (internalPruningComponent Q γ c) ∧
      IsClosed (internalPruningComponent Q γ c) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have he : internalPruningComponent Q γ (ConnectedComponents.mk p) = connectedComponent p := by
    ext q
    exact ConnectedComponents.coe_eq_coe'
  rw [he]
  exact ⟨isConnected_connectedComponent, isClosed_connectedComponent⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}
  (R : IntrinsicPiece (A.model g n X))
  (β : Fin m → R.model.curves.Primitive)

def internalPruningProjection : Fin m → H.Primitive g n X :=
  fun e => (A.primitiveEquiv g n X).symm (R.primitiveProjection (β e))

theorem internalPruningProjection_trace (e : Fin m) :
    pruningTrace A (internalPruningProjection A R β) e =
      R.point '' R.model.curves.trace (β e) := by
  rw [pruningTrace, internalPruningProjection, Equiv.apply_symm_apply,
    intrinsicPiece_trace_projection]

/-- Projection gives the same traces as subsets of the original ambient
root interior and preserves the full summed length. -/
theorem internalPruningProjection_geometry
    (hsimple : ∀ e, SimpleTrace R.model (β e))
    (hdis : ∀ e j, e ≠ j → Disjoint (R.model.curves.trace (β e)) (R.model.curves.trace (β j)))
    (hint : ∀ e, R.model.curves.trace (β e) ⊆ intrinsicInterior R.model) :
    let f := internalPruningProjection A R β
    Function.Injective f ∧
      (∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e))) ∧
      (∀ e j, e ≠ j → Disjoint (pruningTrace A f e) (pruningTrace A f j)) ∧
      (∀ e, pruningTrace A f e ⊆ R.point '' intrinsicInterior R.model) ∧
      ∑ e, H.length (f e) = ∑ e, R.model.curves.length (β e) := by
  let f := internalPruningProjection A R β
  have heq (e : Fin m) : A.primitiveEquiv g n X (f e) = R.primitiveProjection (β e) :=
    (A.primitiveEquiv g n X).apply_symm_apply _
  have hd e j (hne : e ≠ j) : Disjoint (pruningTrace A f e) (pruningTrace A f j) := by
    rw [pruningTrace, pruningTrace, heq, heq]
    exact interior_projected_traces_disjoint R _ _ (hint e) (hint j) (hdis e j hne)
  refine ⟨?_, ?_, hd, ?_, ?_⟩
  · intro e j he
    by_contra hn
    have h := hd e j hn
    change f e = f j at he
    rw [pruningTrace, pruningTrace, he] at h
    exact (primitive_trace_nonempty (A.model g n X) _).ne_empty (disjoint_self.mp h)
  · intro e
    rw [heq]
    exact interior_primitive_projection_simple R _ (hsimple e) (hint e)
  · intro e
    rw [internalPruningProjection_trace]
    exact image_mono (hint e)
  · apply Finset.sum_congr rfl
    intro e _
    rw [← A.length_eq, heq, R.length_preserved]

private theorem preimage_cutComplement_internalPruningProjection
    (hi : Function.Injective R.point) :
    R.point ⁻¹' cutComplement A (internalPruningProjection A R β) =
      internalPruningComplement R β := by
  ext p
  constructor
  · intro hp e hpe
    apply hp e
    change R.point p ∈ pruningTrace A (internalPruningProjection A R β) e
    rw [internalPruningProjection_trace]
    exact ⟨p, hpe, rfl⟩
  · intro hp e hpe
    change R.point p ∈ pruningTrace A (internalPruningProjection A R β) e at hpe
    rw [internalPruningProjection_trace] at hpe
    obtain ⟨q, hq, he⟩ := hpe
    exact hp e (hi he ▸ hq)

/-- The actual connected components of the intrinsic complement transport
to two disjoint connected sides that are closed relative to the ambient
cut complement. Boundary incidence is retained pointwise on both sides. -/
theorem closed_embedded_internal_pruning_sides
    (hEmb : IsClosedEmbedding R.point)
    (htwo : Nat.card (ConnectedComponents (internalPruningComplement R β)) = 2)
    (hfront : ∀ e c, R.model.curves.trace (β e) ⊆
      frontier (internalPruningSide R β c)) :
    let f := internalPruningProjection A R β
    ∃ c d : ConnectedComponents (internalPruningComplement R β),
      let left := R.point '' internalPruningSide R β c
      let right := R.point '' internalPruningSide R β d
      c ≠ d ∧
      left ∪ right = range R.point ∩ cutComplement A f ∧
      IsConnected left ∧ IsConnected right ∧
      IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' left) ∧
      IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' right) ∧
      Disjoint left right ∧
      ∀ e, pruningTrace A f e ⊆ closure left ∧ pruningTrace A f e ⊆ closure right := by
  let f := internalPruningProjection A R β
  let M := ConnectedComponents (internalPruningComplement R β)
  have hcard : (univ : Set M).ncard = 2 := by rwa [ncard_univ]
  obtain ⟨c, d, hne, hall⟩ := Set.ncard_eq_two.mp hcard
  have hv (j : M) : j = c ∨ j = d := by
    have hj : j ∈ (univ : Set M) := mem_univ _
    rwa [hall, mem_insert_iff, mem_singleton_iff] at hj
  have hpre := preimage_cutComplement_internalPruningProjection A R β hEmb.injective
  let side := fun j => R.point '' internalPruningSide R β j
  have hconn j : IsConnected (side j) :=
    ((internalPruningComponent_connected_closed R β j).1.image _
      continuous_subtype_val.continuousOn).image _ hEmb.continuous.continuousOn
  have hclosed j : IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' side j) := by
    obtain ⟨t, ht, htEq⟩ := IsInducing.subtypeVal.isClosed_iff.mp
      (internalPruningComponent_connected_closed R β j).2
    have he : (Subtype.val : cutComplement A f → _) ⁻¹' side j =
        (Subtype.val : cutComplement A f → _) ⁻¹' (R.point '' t) := by
      ext p
      constructor
      · rintro ⟨x, ⟨q, hq, rfl⟩, he⟩
        refine ⟨q.val, ?_, he⟩
        change q ∈ Subtype.val ⁻¹' t
        rwa [htEq]
      · rintro ⟨q, hq, he⟩
        have hqI : q ∈ internalPruningComplement R β := by
          rw [← hpre]
          change R.point q ∈ cutComplement A f
          rw [he]
          exact p.property
        refine ⟨q, ⟨⟨q, hqI⟩, ?_, rfl⟩, he⟩
        rw [← htEq]
        exact hq
    rw [he]
    exact (hEmb.isClosedMap t ht).preimage continuous_subtype_val
  have hs j : side j ⊆ range R.point ∩ cutComplement A f := by
    rintro p ⟨_, ⟨x, _, rfl⟩, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    change x.val ∈ R.point ⁻¹' cutComplement A (internalPruningProjection A R β)
    rw [hpre]
    exact x.property
  have hsplit : side c ∪ side d = range R.point ∩ cutComplement A f := by
    apply (union_subset (hs c) (hs d)).antisymm
    rintro p ⟨⟨x, rfl⟩, hx⟩
    have hx' : x ∈ internalPruningComplement R β := by
      rw [← hpre]
      exact hx
    let q : internalPruningComplement R β := ⟨x, hx'⟩
    exact (hv (ConnectedComponents.mk q)).imp
      (fun he => ⟨x, ⟨q, he, rfl⟩, rfl⟩) (fun he => ⟨x, ⟨q, he, rfl⟩, rfl⟩)
  have hdis : Disjoint (side c) (side d) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ⟨_, ⟨x, hx, rfl⟩, hxp⟩
    have he : q = x := Subtype.ext (hEmb.injective (hqp.trans hxp.symm))
    exact hne (hq.symm.trans (he.symm ▸ hx))
  have hfront' e j : pruningTrace A f e ⊆ closure (side j) := by
    rw [internalPruningProjection_trace]
    exact (image_mono ((hfront e j).trans frontier_subset_closure)).trans
      (image_closure_subset_closure_image hEmb.continuous)
  exact ⟨c, d, hne, hsplit, hconn c, hconn d, hclosed c, hclosed d, hdis,
    fun e => ⟨hfront' e c, hfront' e d⟩⟩

end WP.V5.EndpointCuts
