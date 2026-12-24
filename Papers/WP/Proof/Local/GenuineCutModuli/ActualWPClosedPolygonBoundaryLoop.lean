import Mathlib.Tactic.Ring
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonPunctureHolonomy
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPLoopSubdivision

/-! The actual boundary loop is subdivided at the original polygon corners,
and the clockwise puncture word reads the same ordered handle holonomy. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PartialMatchingClassification.FiniteSideMatching
open WP.V5.GenuineChildCut

private abbrev closedBoundaryLength (p : ℕ) : ℕ := (orientableBoundaryWord p 0).length

local notation "N" => closedBoundaryLength

private def actualClosedPolygonBoundaryPoint (p : ℕ) (hp : 1 ≤ p)
    (t : unitInterval) : ActualClosedPuncturedPolygon p :=
  actualClosedPolygonGraphInclusion p hp
    ⟨Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal t),
      ⟨Complex.ClosedUnitDisc.bdyPtOfReal t, Circle.norm_coe _, rfl⟩⟩

theorem actualClosedPolygonBoundaryDisk_continuous :
    Continuous (fun t : unitInterval => Complex.ClosedUnitDisc.bdyPtOfReal t) := by
  apply continuous_induced_rng.2
  change Continuous (fun t : unitInterval => (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ))
  exact continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))

private theorem actualClosedPolygonBoundaryPoint_continuous (p : ℕ) (hp : 1 ≤ p) :
    Continuous (actualClosedPolygonBoundaryPoint p hp) := by
  exact (actualClosedPolygonGraphInclusion p hp).continuous.comp
    ((continuous_quot_mk.comp actualClosedPolygonBoundaryDisk_continuous).subtype_mk _)

private theorem actualClosedPolygonLabel_none (p : ℕ) (v : Corner p 0) :
    label p 0 v = none := by
  cases h : label p 0 v with
  | none => rfl
  | some i => exact Fin.elim0 i

private theorem actualClosedPolygonBoundaryPoint_corner (p : ℕ) (hp : 1 ≤ p)
    (v : Corner p 0) (t : unitInterval) (ht : (t : ℝ) = (v.val : ℝ) / N p) :
    actualClosedPolygonBoundaryPoint p hp t = actualClosedPolygonPuncturedRoot p hp := by
  apply Subtype.ext
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal t) = vertex p 0 (.inl hp) none
  rw [ht]
  have hv := corner_eq_vertex p 0 (.inl hp) v
  rw [actualClosedPolygonLabel_none] at hv
  simpa only [cornerPoint, WP.Topology.PartialMatchingClassification.FiniteSideMatching.arc,
    show ((0 : unitInterval) : ℝ) = 0 from rfl, add_zero] using hv

private theorem actualClosedPolygonBoundaryPoint_zero (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonBoundaryPoint p hp 0 = actualClosedPolygonPuncturedRoot p hp :=
  actualClosedPolygonBoundaryPoint_corner p hp (base p 0 (.inl hp)) 0 (by
    have hBase : (base p 0 (.inl hp)).val = 0 := rfl
    rw [hBase, Nat.cast_zero, zero_div]
    exact (show ((0 : unitInterval) : ℝ) = 0 from rfl))

private theorem actualClosedPolygonBoundaryPoint_one (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonBoundaryPoint p hp 1 = actualClosedPolygonPuncturedRoot p hp := by
  rw [← actualClosedPolygonBoundaryPoint_zero p hp]
  apply Subtype.ext
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal 1) =
    Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal 0)
  apply congrArg (Quot.mk (OrientableRel p 0))
  simpa using Complex.ClosedUnitDisc.bdyPtOfReal_add_int 0 1

/-- The actual positively oriented polygon perimeter, based at the original vertex. -/
def actualClosedPolygonBoundaryLoop (p : ℕ) (hp : 1 ≤ p) :
    Path (actualClosedPolygonPuncturedRoot p hp) (actualClosedPolygonPuncturedRoot p hp) where
  toFun := actualClosedPolygonBoundaryPoint p hp
  continuous_toFun := actualClosedPolygonBoundaryPoint_continuous p hp
  source' := actualClosedPolygonBoundaryPoint_zero p hp
  target' := actualClosedPolygonBoundaryPoint_one p hp

theorem actualClosedPolygonBoundaryLoop_apply (p : ℕ) (hp : 1 ≤ p) (t : unitInterval) :
    (actualClosedPolygonBoundaryLoop p hp t).val =
      Quot.mk (OrientableRel p 0) (Complex.ClosedUnitDisc.bdyPtOfReal t) := rfl

private def actualClosedPolygonBoundaryMesh (p : ℕ) (hp : 1 ≤ p)
    (i : Fin (N p + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / N p, by
    have hn : (0 : ℝ) < N p := Nat.cast_pos.mpr (word_pos p 0 (.inl hp))
    exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_le_one hn).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))⟩⟩

private theorem actualClosedPolygonBoundaryMesh_zero (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonBoundaryMesh p hp 0 = 0 := by
  apply Subtype.ext
  simp [actualClosedPolygonBoundaryMesh]

private theorem actualClosedPolygonBoundaryMesh_last (p : ℕ) (hp : 1 ≤ p) :
    actualClosedPolygonBoundaryMesh p hp (Fin.last (N p)) = 1 := by
  apply Subtype.ext
  change ((N p : ℕ) : ℝ) / N p = 1
  exact div_self (ne_of_gt (Nat.cast_pos.mpr (word_pos p 0 (.inl hp))))

private theorem actualClosedPolygonBoundaryMesh_point (p : ℕ) (hp : 1 ≤ p)
    (i : Fin (N p + 1)) :
    actualClosedPolygonBoundaryLoop p hp (actualClosedPolygonBoundaryMesh p hp i) =
      actualClosedPolygonPuncturedRoot p hp := by
  by_cases hi : i.val < N p
  · exact actualClosedPolygonBoundaryPoint_corner p hp ⟨i.val, hi⟩ _ rfl
  · have he : i = Fin.last (N p) := by
      apply Fin.ext
      rw [Fin.val_last]
      exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi)
    rw [he, actualClosedPolygonBoundaryMesh_last]
    exact (actualClosedPolygonBoundaryLoop p hp).target

private theorem actualClosedPolygonArc_subpath (p : ℕ) (hp : 1 ≤ p)
    (i : Corner p 0) (u : unitInterval) :
    (((actualClosedPolygonBoundaryLoop p hp).subpath
      (actualClosedPolygonBoundaryMesh p hp i.castSucc)
      (actualClosedPolygonBoundaryMesh p hp i.succ)) u).val =
      Quot.mk (OrientableRel p 0) ((matching p 0).arc i u) := by
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal
    (Set.Icc.convexComb (actualClosedPolygonBoundaryMesh p hp i.castSucc)
      (actualClosedPolygonBoundaryMesh p hp i.succ) u : ℝ)) =
    Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + u) / N p))
  apply congrArg (Quot.mk _)
  apply congrArg Complex.ClosedUnitDisc.bdyPtOfReal
  rw [Set.Icc.coe_convexComb]
  change (1 - (u : ℝ)) * ((i.val : ℝ) / N p) +
      (u : ℝ) * (((i.val + 1 : ℕ) : ℝ) / N p) =
    ((i.val : ℝ) + u) / N p
  simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  ring

private theorem actualClosedPolygonMate_ne (p : ℕ) (i : Corner p 0) :
    (matching p 0).mate i ≠ i := by
  change mate p 0 i ≠ i
  rcases corner_decomposition p 0 i with ⟨k, j, rfl⟩ | ⟨j, _, _⟩
  · rw [mate_H]
    intro h
    have hVal := congrArg Fin.val h
    simp only [orientableHandlePosition_val] at hVal
    fin_cases j <;> norm_num at hVal
  · exact Fin.elim0 j

private def actualClosedPolygonDartLoop (p : ℕ) (hp : 1 ≤ p) :
    SignedDart (Edge p 0) →
    Path (actualClosedPolygonPuncturedRoot p hp) (actualClosedPolygonPuncturedRoot p hp)
  | .pos e => actualClosedPolygonOriginalEdgeLoop p hp e
  | .neg e => (actualClosedPolygonOriginalEdgeLoop p hp e).symm

private theorem actualClosedPolygonDartLoop_arc (p : ℕ) (hp : 1 ≤ p)
    (i : Corner p 0) (u : unitInterval) :
    (actualClosedPolygonDartLoop p hp ((orientableBoundaryWord p 0).get i) u).val =
      Quot.mk (OrientableRel p 0) ((matching p 0).arc i u) := by
  rcases occurrence_positive_or_mate p 0 i with ⟨e, rfl | rfl⟩
  · rw [get_position]
    rfl
  · have hne := actualClosedPolygonMate_ne p (position e)
    rw [mate_position_dart e hne]
    change Quot.mk _ ((matching p 0).arc (position e) (unitInterval.symm u)) = _
    have hRel : (matching p 0).relation
        ((matching p 0).arc (position e) (unitInterval.symm u))
        ((matching p 0).arc ((matching p 0).mate (position e)) u) :=
      ⟨position e, hne, unitInterval.symm u, rfl, by rw [unitInterval.symm_symm]⟩
    exact congrArg (matchingBenchmarkHomeomorph p 0) (Quot.sound hRel)

private theorem actualClosedPolygonBoundarySubpath_holonomy {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p)
    (ρ : FundamentalGroup (ActualClosedPuncturedPolygon p)
        (actualClosedPolygonPuncturedRoot p hp) →* G)
    (assignment : Edge p 0 → G)
    (hEdge : ∀ e, ρ (FundamentalGroup.fromPath
      (.mk (actualClosedPolygonOriginalEdgeLoop p hp e))) = assignment e) (i : Corner p 0) :
    ρ (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk ((actualClosedPolygonBoundaryLoop p hp).subpath
        (actualClosedPolygonBoundaryMesh p hp i.castSucc)
        (actualClosedPolygonBoundaryMesh p hp i.succ))).cast
        (actualClosedPolygonBoundaryMesh_point p hp i.castSucc).symm
        (actualClosedPolygonBoundaryMesh_point p hp i.succ).symm)) =
      actualClosedPolygonSignedValue assignment ((orientableBoundaryWord p 0).get i) := by
  rw [← Path.Homotopic.Quotient.mk_cast]
  have hPath : ((actualClosedPolygonBoundaryLoop p hp).subpath
      (actualClosedPolygonBoundaryMesh p hp i.castSucc)
      (actualClosedPolygonBoundaryMesh p hp i.succ)).cast
      (actualClosedPolygonBoundaryMesh_point p hp i.castSucc).symm
      (actualClosedPolygonBoundaryMesh_point p hp i.succ).symm =
        actualClosedPolygonDartLoop p hp ((orientableBoundaryWord p 0).get i) := by
    apply Path.ext
    funext u
    exact Subtype.ext ((actualClosedPolygonArc_subpath p hp i u).trans
      (actualClosedPolygonDartLoop_arc p hp i u).symm)
  rw [hPath]
  cases (orientableBoundaryWord p 0).get i with
  | pos e => exact hEdge e
  | neg e =>
    change ρ (FundamentalGroup.fromPath (.mk (actualClosedPolygonOriginalEdgeLoop p hp e).symm)) =
      (assignment e)⁻¹
    rw [Path.Homotopic.Quotient.mk_symm, ← FundamentalGroup.inv_def, map_inv,
      hEdge]

/-- A representation of the original punctured polygon reads the
clockwise perimeter as the marked word from its actual positive edge values. -/
theorem actualClosedPolygonClockwiseBoundary_holonomy_of_edges {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p)
    (ρ : FundamentalGroup (ActualClosedPuncturedPolygon p)
        (actualClosedPolygonPuncturedRoot p hp) →* G)
    (A B : Fin p → G)
    (hA : ∀ i, ρ (FundamentalGroup.fromPath
      (.mk (actualClosedPolygonOriginalEdgeLoop p hp (.a i)))) = (A i)⁻¹)
    (hB : ∀ i, ρ (FundamentalGroup.fromPath
      (.mk (actualClosedPolygonOriginalEdgeLoop p hp (.b i)))) = (B i)⁻¹) :
    ρ (FundamentalGroup.fromPath (.mk (actualClosedPolygonBoundaryLoop p hp).symm)) =
      actualMarkedHandlePrefix A B (Fin.last p) := by
  let assign := actualClosedPolygonHandleAssignments (fun i => (A i)⁻¹) (fun i => (B i)⁻¹)
  have hEdge (e : Edge p 0) :
      ρ (FundamentalGroup.fromPath
        (.mk (actualClosedPolygonOriginalEdgeLoop p hp e))) = assign e := by
    cases e with
    | a i => exact hA i
    | b i => exact hB i
    | c i => exact Fin.elim0 i
    | h i => exact Fin.elim0 i
  rw [Path.Homotopic.Quotient.mk_symm, ← FundamentalGroup.inv_def, map_inv]
  rw [WP.Topology.inverseHolonomy_eq_orderedProduct_of_subdivision ρ
    (actualClosedPolygonBoundaryLoop p hp) (actualClosedPolygonBoundaryMesh p hp)
    (actualClosedPolygonBoundaryMesh_zero p hp) (actualClosedPolygonBoundaryMesh_last p hp)
    (actualClosedPolygonBoundaryMesh_point p hp)]
  simp only [actualClosedPolygonBoundarySubpath_holonomy p hp ρ assign hEdge]
  simp only [List.get_eq_getElem]
  rw [List.ofFn_getElem_eq_map (orientableBoundaryWord p 0)
    (fun dart => (actualClosedPolygonSignedValue assign dart)⁻¹)]
  exact actualClosedPolygonSignedWord_inverse_product A B

/-- The clockwise perimeter has the actual marked closed-surface relation in
the gauge that assigns the inverses of the marked holonomies to positive sides. -/
theorem actualClosedPolygonClockwiseBoundary_holonomy {G : Type*} [Group G]
    (p : ℕ) (hp : 1 ≤ p) (A B : Fin p → G) :
    actualClosedPolygonPunctureHolonomy p hp
      (actualClosedPolygonHandleAssignments (fun i => (A i)⁻¹) (fun i => (B i)⁻¹))
      (FundamentalGroup.fromPath (.mk (actualClosedPolygonBoundaryLoop p hp).symm)) =
      actualMarkedHandlePrefix A B (Fin.last p) := by
  let assign := actualClosedPolygonHandleAssignments (fun i => (A i)⁻¹) (fun i => (B i)⁻¹)
  exact actualClosedPolygonClockwiseBoundary_holonomy_of_edges p hp
    (actualClosedPolygonPunctureHolonomy p hp assign) A B
    (fun i => actualClosedPolygonPunctureHolonomy_edge p hp assign (.a i))
    (fun i => actualClosedPolygonPunctureHolonomy_edge p hp assign (.b i))

end WP.Topology.CanonicalOrientableEuler
