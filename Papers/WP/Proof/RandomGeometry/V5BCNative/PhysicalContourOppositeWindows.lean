import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitEndpoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafMesh
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowVertices

/-! The original vertex-window count and leaf mesh on the physical
positive-abscissa traversal of the same labelled finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Reading the original edges in physical opposite order starts and
ends at the same old root leaf. -/
theorem contourOppositeVisits_head_last (T : AngleTree) :
    (contourOppositeVisits T).head? = some ([],true) ∧
    (contourOppositeVisits T).getLast? = some ([],false) := by
  cases T with
  | nil => exact ⟨rfl,rfl⟩
  | node _ _ _ =>
    exact ⟨rfl, by simp only [contourOppositeVisits,List.getLast?_append,List.getLast?_singleton,Option.some_or]⟩

/-- Consecutive physical opposite visits meet at their exact original
vertex label. -/
theorem contourOppositeVisits_isChain (T : AngleTree) :
    (contourOppositeVisits T).IsChain contourVisitsJoin := by
  induction T with
  | nil => simp [contourOppositeVisits,contourVisitsJoin,contourVisitStart,contourVisitEnd]
  | node _ L R ihL ihR =>
    exact contour_visits_node_isChain true false _ _ ihR ihL (contourOppositeVisits_head_last R).1
      (contourOppositeVisits_head_last R).2 (contourOppositeVisits_head_last L).1 (contourOppositeVisits_head_last L).2

/-- The original physical opposite window contains the same number of
complete radius-two vertices as the exactly reflected usual window. -/
theorem finiteContourOpposite_radius_two_complete_vertices (t : FiniteTree) (s u : I) :
    ∃ G : Finset (Vertex (.inl t)),
      2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
        (G.card:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        finiteContourOppositeEdgeFullyVisited t e s u := by
  obtain ⟨G,hCard,hWindow⟩ := finiteContour_radius_two_complete_vertices t (unitInterval.symm u) (unitInterval.symm s)
  refine ⟨G,?_,fun v hv e he => (finiteContourOppositeEdgeFullyVisited_iff t e s u).2 (hWindow v hv e he)⟩
  change 2*(t.1.numLeaves:ℝ)*((1-(s:ℝ))-(1-(u:ℝ))) ≤ _ at hCard
  simpa only [sub_sub_sub_cancel_left] using hCard

/-- The same deterministic mesh bounds the error of rounding to the
nearest of the same true labelled leaves on the physical opposite clock. -/
theorem actualOppositeContourLeafTimes_mesh (t : StrictFiniteTree 0) (s : I) :
    ∃ i : Fin (t.val.1.numLeaves+1),
      |(s:ℝ)-actualOppositeContourLeafTimes t.val.1.numLeaves t i| ≤ finiteContourLeafMesh t.val := by
  obtain ⟨i,hi⟩ := actualFiniteContourLeafTimes_mesh t (unitInterval.symm s)
  refine ⟨i,?_⟩
  change |(1-(s:ℝ))-finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i)| ≤ _ at hi
  change |(s:ℝ)-(1-finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i))| ≤ _
  rw [show (s:ℝ)-(1-finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i)) =
    -((1-(s:ℝ))-finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i)) by ring,abs_neg]
  exact hi

end WP.V5.Brownian.BC
