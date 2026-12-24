import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalSuccessorReconstruction

/-! Distance to the distinguished vertex recovers the outgoing darts of the
original construction, hence detects the original edge endpoints of each face. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

variable (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
  (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)

local notation "D" => Dart (List.length (finiteContourEdgeVisits t))
local notation "C" => physicalFiniteLabelledContour t label hlabel

private theorem physicalSuccessor_dist_cast (x : Option (Vertex (.inl t))) :
    ((C).contour.successorGraph.dist x none : ℤ) =
      (C).contour.pointedLabel x - (C).contour.pointedLabel none := by
  cases x with
  | none => simp
  | some v =>
    rw [(C).contour.successorGraph_dist_point]
    change label v - (C).contour.minimum + 1 = label v - ((C).contour.minimum - 1)
    omega

/-- The orientation used to construct the map is recoverable from its
unoriented graph and its distinguished point. -/
theorem physicalSuccessorDart_descends_iff (d : D) :
    (C).contour.successorGraph.dist ((C).dartVertex (dartFlip d)) none + 1 =
      (C).contour.successorGraph.dist ((C).dartVertex d) none ↔ d.2 = false := by
  rcases d with ⟨i, b⟩
  have hlabel' := (C).contour.down_pointedLabel ((C).down_edgeTarget i)
  have hi := physicalSuccessor_dist_cast t label hlabel (some ((C).vertex i))
  have hj := physicalSuccessor_dist_cast t label hlabel ((C).edgeTarget i)
  have hdist :
      (C).contour.successorGraph.dist ((C).edgeTarget i) none + 1 =
        (C).contour.successorGraph.dist (some ((C).vertex i)) none := by omega
  cases b
  · change (_ = _) ↔ false = false
    exact ⟨fun _ => rfl, fun _ => hdist⟩
  · change (C).contour.successorGraph.dist (some ((C).vertex i)) none + 1 =
      (C).contour.successorGraph.dist ((C).edgeTarget i) none ↔ true = false
    simp only [Bool.true_eq_false, iff_false]
    omega

/-- The old edges are the pairs of vertex orbits picked out by the two
distance-decreasing darts in each successor face. -/
theorem physicalSuccessorRecoveredAdjacency_iff_descending
    (x y : PhysicalSuccessorVertex t label hlabel) :
    physicalSuccessorRecoveredAdjacency t label hlabel x y ↔
      ∃ d e : D, d ≠ e ∧
        (⟦d⟧ : PhysicalSuccessorFace t label hlabel) = ⟦e⟧ ∧
        x = ⟦d⟧ ∧ y = ⟦e⟧ ∧
        (C).contour.successorGraph.dist ((C).dartVertex (dartFlip d)) none + 1 =
          (C).contour.successorGraph.dist ((C).dartVertex d) none ∧
        (C).contour.successorGraph.dist ((C).dartVertex (dartFlip e)) none + 1 =
          (C).contour.successorGraph.dist ((C).dartVertex e) none := by
  constructor
  · rintro ⟨i, j, hne, hf, hx, hy⟩
    exact ⟨(i, false), (j, false), fun h => hne (congrArg Prod.fst h), hf, hx, hy,
      (physicalSuccessorDart_descends_iff t label hlabel _).mpr rfl,
      (physicalSuccessorDart_descends_iff t label hlabel _).mpr rfl⟩
  · rintro ⟨⟨i, a⟩, ⟨j, b⟩, hne, hf, hx, hy, hd, he⟩
    have ha : a = false := (physicalSuccessorDart_descends_iff t label hlabel _).mp hd
    have hb : b = false := (physicalSuccessorDart_descends_iff t label hlabel _).mp he
    subst a
    subst b
    exact ⟨i, j, fun h => hne (congrArg (fun k => (k, false)) h), hf, hx, hy⟩

end WP.V5.Brownian.BC
