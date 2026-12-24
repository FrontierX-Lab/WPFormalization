import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestEdges.Mixed

/-! Addresses, angles, labels and full subtrees at the original ports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open CyclicReroot RootForestAddresses HeadBlob RootChildObservation BoundaryPayload

def PortState (w : Spine 0) (s : Shape) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Trajectory) (j : LeafNodeIndex s)
    (q : TraceState) : Prop :=
  (j = i → ∃ k, q = .spine k ∧ ∀ n, w.val (k+n) = v n) ∧
  (j ≠ i → q = entry (f j))

theorem assemble_read (w : Spine 0) (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Trajectory) (hw : w.val = assemble s x i f v) :
    Tracks (.inr w) (.spine 0) s x (PortState w s i f v) := by
  refine assemble_tracks w s x i f v 0 (fun n => by rw [Nat.zero_add,hw]) _
    (fun j hj => ⟨fun h => (hj h).elim, fun _ => rfl⟩)
    (fun k hk => ⟨fun _ => ⟨k,rfl,hk⟩, fun h => (h rfl).elim⟩)

theorem assemble_coordinates (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2)) (w : Spine 0)
    (hw : w.val = assemble s x i f v.val) : RootCoordinates w (graftSeed s x i f v) := by
  intro j
  change InteriorIndex (incomingRedPatch s) at j
  rcases j with j | j
  · change CubicIndex s at j
    let p := nodeAddress s (embedCubicNode s j)
    let t : FiniteTree := ⟨s,x⟩
    have ho := (assemble_read w s x i f v.val hw).1 j 0
    rw [observeFrom_finite (.inr w) (.inl t)] at ho
    have h' : (trace (.inr w) ([] ++ p)).map (fun q => (nodeAngles (.inr w) q.1,q.2)) =
        ((trace (.inl t) p).map (fun q => (nodeAngles (.inl t) q.1,q.2))).map
          (fun q => (q.1,q.2+0)) := by
      simp only [add_zero,Option.map_map,Function.comp_def]
      exact ho
    have hp : ValidAddress (.inl t) p :=
      (vertexIndexEquiv t (.inr (embedCubicNode s j))).property
    obtain ⟨hs,ha,hl⟩ := observation_vertices _ _ [] p 0 h' hp
    rw [add_zero] at hl
    refine ⟨addressVertex _ _ hs,?_⟩
    change _ = (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl j))).val ∧
      _ = vertexAngles _ (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl j))) ∧
      _ = incomingLabel _ (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (.inl j)))
    rw [vertexPartition_cubic]
    exact ⟨rfl,ha,hl⟩
  · cases j
    exact ⟨rootVertex _,rfl,rfl,rfl⟩

theorem assemble_children (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f : LeafNodeIndex s → FiniteTree) (v : Spine (Real.pi / 2)) (w : Spine 0)
    (hw : w.val = assemble s x i f v.val) : WholeRootChildren w (graftSeed s x i f v) := by
  intro j
  let D := graftSeed s x i f v
  let J := blackNodeEquiv s j
  let L := incomingLabel (patchCode D) (patchStub D j)
  let a := nodeAddress s (embedLeafNode s J)
  have ha : (patchStub D j).val = some a := (actual_black_port_address s x j).symm
  obtain ⟨q,hq,ht⟩ := (assemble_read w s x i f v.val hw).2 J 0
  rw [traceFrom_finite_sameCode (.inr w) (patchCode D)] at ht
  have htrace : trace (.inr w) a = some (q,L) := by
    unfold L incomingLabel
    rw [ha]
    exact ht
  refine ⟨a,L,ha,rfl,?_⟩
  split
  next hj =>
    have he : J = i := congrArg (blackNodeEquiv s) hj
    obtain ⟨m,rfl,hm⟩ := hq.1 he
    exact ⟨m,htrace,fun n => (hm n).symm⟩
  next hj =>
    have he : J ≠ i := fun h => hj ((blackNodeEquiv s).injective h)
    rw [hq.2 he] at htrace
    exact ⟨decode (f J).1 (f J).2,htrace,ComponentPruning.pack_decode _ _⟩

end WP.V5.Brownian.BC.P0AuthorRebase
