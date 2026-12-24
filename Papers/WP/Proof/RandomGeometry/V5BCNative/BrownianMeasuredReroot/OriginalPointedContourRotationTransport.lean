import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedRotationIso
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSamePointReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRootedQuadrangulationMetric

/-! The old successor distance can be read from the rotation system.
A point-preserving isomorphism transports each original descending dart. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open FiniteLabelledContour SimpleGraph

section Graph

variable {U : Type} {l m : ℕ}
  (a : FiniteLabelledContour U l) (A : a.OppositeCornerPairing)
  (hl : l = 2 * m) (hu : Nat.card U = m + 1) (x : Dart l)

local notation "Q" => successorRootedQuadRotation a A hl hu x
local notation "V" => successorRootedQuadVertexEquiv a A hl hu x

/-- The finite successor graph is exactly the graph on the vertex cycles
of its physical rotation system. -/
def successorRotationGraphIso : (Q).vertexGraph ≃g a.contour.successorGraph where
  toEquiv := V
  map_rel_iff' := by
    intro i j
    constructor
    · intro h
      obtain ⟨d, hd, he⟩ := (a.adjacent_iff_exists_dart _ _).mp h
      refine ⟨fun heq => h.ne (congrArg (V) heq), quadDartEquiv hl d, ?_, ?_⟩
      · apply (V).injective
        rwa [successorRootedQuadVertexEquiv_mk]
      · apply (V).injective
        rwa [← quadDartEquiv_flip, successorRootedQuadVertexEquiv_mk]
    · rintro ⟨_, r, rfl, rfl⟩
      obtain ⟨d, rfl⟩ := (quadDartEquiv hl).surjective r
      rw [← quadDartEquiv_flip, successorRootedQuadVertexEquiv_mk,
        successorRootedQuadVertexEquiv_mk]
      exact (a.adjacent_iff_exists_dart _ _).mpr ⟨d, rfl, rfl⟩

theorem successorRotationGraph_dist (i j : (Q).Vertex) :
    a.contour.successorGraph.dist (V i) (V j) = (Q).vertexGraph.dist i j := by
  let e := successorRotationGraphIso a A hl hu x
  have hLe {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
      (hC : G.Connected) (f : G →g H) (x y : A) :
      H.dist (f x) (f y) ≤ G.dist x y := by
    obtain ⟨w, hw⟩ := hC.exists_walk_length_eq_dist x y
    calc
      H.dist (f x) (f y) ≤ (w.map f).length := SimpleGraph.dist_le _
      _ = G.dist x y := by simpa using hw
  refine le_antisymm (hLe (Q).vertexGraph_connected e.toHom i j) ?_
  have h := hLe a.repointed_successorGraph_connected e.symm.toHom (e i) (e j)
  change (Q).vertexGraph.dist (e.symm (e i)) (e.symm (e j)) ≤
    a.contour.successorGraph.dist (e i) (e j) at h
  rwa [RelIso.symm_apply_apply, RelIso.symm_apply_apply] at h

end Graph

namespace SignedPlaneTree

variable {m : ℕ} (hm : 0 < m) (s t : SignedPlaneTree m)

abbrev Rank := PlaneSpatialRank (originalPlaneSpatialTree s.1) 0
abbrev Size := (originalPlaneSpatialContour (originalPlaneSpatialTree s.1) 0).length

/-- Distance on the original signed tree's successor graph, read in map coordinates. -/
theorem vertex_dist (i j : (s.rotation hm).Vertex) :
    (s.contour hm).contour.successorGraph.dist (s.vertexEquiv hm i) (s.vertexEquiv hm j) =
      (s.rotation hm).vertexGraph.dist i j :=
  successorRotationGraph_dist (s.contour hm) (s.pairing hm) s.duration (s.vertices hm)
    (s.rootDart hm) i j

/-- The original vertex incident to a marked oriented dart. -/
def atDart (d : Dart s.Size) : (s.rotation hm).Vertex := ⟦quadDartEquiv s.duration d⟧

@[simp] theorem vertex_atDart (d : Dart s.Size) :
    s.vertexEquiv hm (s.atDart hm d) = (s.contour hm).dartVertex d :=
  successorRootedQuadVertexEquiv_mk (s.contour hm) (s.pairing hm) s.duration (s.vertices hm)
    (s.rootDart hm) d

theorem dist_atDart (d : Dart s.Size) :
    (s.contour hm).contour.successorGraph.dist ((s.contour hm).dartVertex d) none =
      (s.rotation hm).vertexGraph.dist (s.atDart hm d) (s.distinguished hm) := by
  rw [← s.vertex_dist hm, s.vertex_atDart, distinguished, Equiv.apply_symm_apply]

variable (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))

/-- The same isomorphism in the original contour coordinates. -/
def contourIso : Dart s.Size ≃ Dart t.Size :=
  (quadDartEquiv s.duration).trans (g.dart.trans (quadDartEquiv t.duration).symm)

local notation "T" => contourIso hm s t g

theorem contourIso_dart (d : Dart s.Size) :
    quadDartEquiv t.duration (T d) = g.dart (quadDartEquiv s.duration d) :=
  (quadDartEquiv t.duration).apply_symm_apply _

theorem contourIso_vertex (d : Dart s.Size) :
    g.vertexMap (s.atDart hm d) = t.atDart hm (T d) := by
  unfold atDart
  rw [contourIso_dart, RootedQuadRotation.Iso.vertexMap_mk]

theorem contourIso_flip (d : Dart s.Size) : T (dartFlip d) = dartFlip (T d) := by
  apply (quadDartEquiv t.duration).injective
  rw [contourIso_dart, quadDartEquiv_flip, quadDartEquiv_flip, contourIso_dart, g.flip_comm]

theorem contourIso_rotate :
    Function.Semiconj (T) ((s.contour hm).vertexRotation (s.pairing hm))
      ((t.contour hm).vertexRotation (t.pairing hm)) := by
  intro d
  apply (quadDartEquiv t.duration).injective
  let e := quadDartEquiv s.duration
  let f := quadDartEquiv t.duration
  have h := g.rotate_comm (e d)
  change g.dart (e ((s.contour hm).vertexRotation (s.pairing hm) (e.symm (e d)))) =
    f ((t.contour hm).vertexRotation (t.pairing hm) (f.symm (g.dart (e d)))) at h
  rw [e.symm_apply_apply] at h
  rw [contourIso_dart]
  exact h

variable (h : g.vertexMap (s.distinguished hm) = t.distinguished hm)

include h in
theorem contourIso_dist (d : Dart s.Size) :
    (s.contour hm).contour.successorGraph.dist ((s.contour hm).dartVertex d) none =
      (t.contour hm).contour.successorGraph.dist ((t.contour hm).dartVertex (T d)) none := by
  rw [s.dist_atDart, t.dist_atDart, ← contourIso_vertex, ← h, g.vertexMap_dist]

/-- A point-preserving isomorphism reads the old orientation of all darts. -/
def descendingIso :
    DescendingIso (s.contour hm) (s.pairing hm) (t.contour hm) (t.pairing hm) s.2 t.2 where
  dart := T
  rotate := contourIso_rotate hm s t g
  flip := contourIso_flip hm s t g
  descend d := by
    unfold repointedDescends
    rw [contourIso_dist hm s t g h, contourIso_dist hm s t g h, contourIso_flip]
  root := by
    apply (quadDartEquiv t.duration).injective
    rw [contourIso_dart]
    exact g.root_eq

end SignedPlaneTree
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
