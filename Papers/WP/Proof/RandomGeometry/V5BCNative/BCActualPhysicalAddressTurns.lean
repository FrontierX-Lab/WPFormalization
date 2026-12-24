import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitEndpoints

/-! The physical depth-first contour follows the four possible turns
at its original folded leaves and cubic vertices. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The four actual turns between adjacent visits inside an original
finite contour interval, excluding the implicit root seam. -/
inductive PhysicalAddressTurn (T : AngleTree) : (List Bool × Bool) → (List Bool × Bool) → Prop
  | leaf (p : List Bool) (h : treeAfter T p = some .nil) :
      PhysicalAddressTurn T (p,true) (p,false)
  | descend (p : List Bool) (ab : ℝ × ℝ) (L R : AngleTree)
      (h : treeAfter T p = some (.node ab L R)) :
      PhysicalAddressTurn T (p,true) (p ++ [false],true)
  | cross (p : List Bool) :
      PhysicalAddressTurn T (p ++ [false],false) (p ++ [true],true)
  | ascend (p : List Bool) :
      PhysicalAddressTurn T (p ++ [true],false) (p,false)

private def prefixVisit (b : Bool) (q : List Bool × Bool) : List Bool × Bool := (b :: q.1, q.2)

private theorem treeAfter_prefixVisit (ab : ℝ × ℝ) (L R : AngleTree)
    (b : Bool) (p : List Bool) :
    treeAfter (.node ab L R) (b :: p) = treeAfter (if b then R else L) p := by
  cases b <;> rfl

private theorem physicalAddressTurn_prefix (ab : ℝ × ℝ) (L R : AngleTree) (b : Bool)
    {q z : List Bool × Bool} (h : PhysicalAddressTurn (if b then R else L) q z) :
    PhysicalAddressTurn (.node ab L R) (prefixVisit b q) (prefixVisit b z) := by
  cases h with
  | leaf p hp =>
    exact .leaf (b :: p) ((treeAfter_prefixVisit ab L R b p).trans hp)
  | descend p angles A B hp =>
    exact .descend (b :: p) angles A B ((treeAfter_prefixVisit ab L R b p).trans hp)
  | cross p => exact .cross (b :: p)
  | ascend p => exact .ascend (b :: p)

/-- Every consecutive pair of literal depth-first visits makes one of
the exact turns of the original angular tree. -/
theorem contourEdgeVisits_physicalAddressTurn_chain (T : AngleTree) :
    (contourEdgeVisits T).IsChain (PhysicalAddressTurn T) := by
  induction T with
  | nil =>
    exact List.isChain_cons_cons.mpr ⟨.leaf [] rfl,List.IsChain.singleton _⟩
  | node ab L R ihL ihR =>
    let T : AngleTree := .node ab L R
    let X := (contourEdgeVisits L).map (prefixVisit false)
    let Y := (contourEdgeVisits R).map (prefixVisit true)
    have hX := List.isChain_map_of_isChain (prefixVisit false)
      (fun _ _ h => physicalAddressTurn_prefix ab L R false h) ihL
    have hY := List.isChain_map_of_isChain (prefixVisit true)
      (fun _ _ h => physicalAddressTurn_prefix ab L R true h) ihR
    have hX₀ : X.head? = some ([false],true) :=
      by simp [X,prefixVisit,(contourEdgeVisits_head_last L).1]
    have hX₁ : X.getLast? = some ([false],false) :=
      by simp [X,prefixVisit,(contourEdgeVisits_head_last L).2]
    have hY₀ : Y.head? = some ([true],true) :=
      by simp [Y,prefixVisit,(contourEdgeVisits_head_last R).1]
    have hY₁ : Y.getLast? = some ([true],false) :=
      by simp [Y,prefixVisit,(contourEdgeVisits_head_last R).2]
    have h₁ : ([([],true)] ++ X).IsChain (PhysicalAddressTurn T) := by
      apply (List.IsChain.singleton _).append hX
      change ∀ x ∈ ([([],true)] : List (List Bool × Bool)).getLast?,
        ∀ y ∈ X.head?, PhysicalAddressTurn T x y
      simp only [List.getLast?_singleton,hX₀,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      exact .descend [] ab L R rfl
    have h₂ : ([([],true)] ++ X ++ Y).IsChain (PhysicalAddressTurn T) := by
      apply h₁.append hY
      change ∀ x ∈ ([([],true)] ++ X).getLast?, ∀ y ∈ Y.head?, PhysicalAddressTurn T x y
      simp only [List.getLast?_append,hX₁,Option.some_or,hY₀,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      exact .cross []
    change ([([],true)] ++ X ++ Y ++ [([],false)]).IsChain (PhysicalAddressTurn T)
    apply h₂.append (List.IsChain.singleton _)
    simp only [List.getLast?_append,hY₁,Option.some_or,List.head?_singleton,Option.mem_def,
      Option.some.injEq]
    rintro _ rfl _ rfl
    exact .ascend []

end WP.V5.Brownian.BC
