import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSubtreeExit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityPhysicalGrid
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryArityConditionedLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourHeightWeakTransfer

/-! The size of every true retained patch is controlled by the
corresponding single increment of the original arity path. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot ComponentPruning WP.V5.Brownian.BC.Geometry

private abbrev Path := C(I, ℝ)

/-- The number of actual directed visits in the retained root patch. -/
def ordinaryRootPhysicalVisitCount (t : FiniteTree) : ℕ :=
  let r := ordinaryRootReadout t
  (contourEdgeVisits (decode r.1.1 r.2.1)).length

/-- A root patch's retained red mark adds at most one true leaf to its
black degree. Each such leaf accounts for at most four binary visits. -/
theorem ordinaryRootPhysicalVisitCount_le_degree (t : FiniteTree) :
    ordinaryRootPhysicalVisitCount t ≤ 4 * (ordinaryRootDegreeMark (ordinaryRootReadout t).1).1 + 2 :=
    by
  let r := ordinaryRootReadout t
  let p := ordinaryRootTagPatch r.1
  have hPort := blackPorts_redBit p
  rw [VertexRoot.totalDegree, leafIndex_card] at hPort
  change blackPorts p + redBit p = r.1.1.numLeaves + 1 at hPort
  have hSize := contourEdgeVisits_length_add_two (decode r.1.1 r.2.1)
  have hNum : (decode r.1.1 r.2.1).numLeaves = r.1.1.numLeaves := by
    rw [FirstCut.native_decode_legacy, WP.V5.BC.decode_numLeaves]
  rw [hNum] at hSize
  have hRed : redBit p ≤ 1 := by unfold redBit; split <;> omega
  have hDegree := ordinaryRootBlackOrder_length r.1
  change (ordinaryRootBlackOrder r.1).length = blackPorts p - 1 at hDegree
  change (contourEdgeVisits (decode r.1.1 r.2.1)).length ≤
    4 * (ordinaryRootBlackOrder r.1).length + 2
  omega

private theorem ordinaryArityWalkAt_succ_of_getElem? (w : List ℕ) (i d : ℕ)
    (h : w[i]? = some d) :
    ordinaryArityWalkAt w (i + 1) = ordinaryArityWalkAt w i + (d : ℤ) - 1 := by
  simp only [ordinaryArityWalkAt, List.take_add_one, h, Option.toList_some, offspringIncrementSum,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  ring

/-- The retained patch degree is read by the exact single arity step
at its ordinary preorder position. -/
theorem originalOrdinaryTreeArityPath_grid_subtree_root_jump
    (t u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool))
    (hq : (actualOrdinaryPreorderPortPaths t)[i]? = some q)
    (hu : treeAfter (decode t.val.val.1 t.val.val.2) q.flatten =
      some (decode u.val.val.1 u.val.val.2)) :
    ∃ hI : i + 1 ≤ (ordinaryMarkedWordReadout t.val.val).length,
      originalOrdinaryTreeArityPath t.val.val (actualMarkedBridgeArityGridTime hI) -
      originalOrdinaryTreeArityPath t.val.val
        (actualMarkedBridgeArityGridTime ((Nat.le_succ i).trans hI)) =
      (((ordinaryRootDegreeMark (ordinaryRootReadout u.val.val).1).1 : ℝ) - 1) /
        Real.sqrt ((ordinaryMarkedWordReadout t.val.val).length : ℝ) := by
  obtain ⟨u₀, before, after, hU, hBefore, hBlock⟩ :=
    actualOrdinaryPreorderPortPaths_subtree_marked_block t i q hq
  have huEq : u₀.val.val = u.val.val :=
    angleTreeEquiv.symm.injective (Option.some.inj (hU.symm.trans hu))
  rw [huEq] at hBlock
  let w := ordinaryMarkedWordReadout t.val.val
  let r := ordinaryRootReadout u.val.val
  have hGet : w[i]? = some (ordinaryRootDegreeMark r.1) := by
    change (ordinaryMarkedWordReadout t.val.val)[i]? = _
    rw [hBlock, ← hBefore, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
      ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
    rfl
  have hi := (List.getElem?_eq_some_iff.mp hGet).1
  have hw : 0 < w.length := Nat.zero_lt_of_lt hi
  have hI : i + 1 ≤ w.length := hi
  refine ⟨hI, ?_⟩
  have hD : (w.map Prod.fst)[i]? = some (ordinaryRootDegreeMark r.1).1 := by
    rw [List.getElem?_map, hGet]
    rfl
  have hWalk := ordinaryArityWalkAt_succ_of_getElem? (w.map Prod.fst) i _ hD
  rw [originalOrdinaryTreeArityPath_grid _ _ hw hI,
    originalOrdinaryTreeArityPath_grid _ _ hw ((Nat.le_succ i).trans hI)]
  change (Real.sqrt (w.length : ℝ))⁻¹ *
      (ordinaryArityWalkAt (w.map Prod.fst) (i + 1) : ℝ) -
      (Real.sqrt (w.length : ℝ))⁻¹ * (ordinaryArityWalkAt (w.map Prod.fst) i : ℝ) =
    (((ordinaryRootDegreeMark r.1).1 : ℝ) - 1) / Real.sqrt (w.length : ℝ)
  rw [hWalk, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
  ring

/-- Under fixed original leaf count, the largest true retained patch
is negligible on the square-root leaf scale. -/
theorem originalHalfType_fixedLeaf_uniform_patch_visitCount_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild (n + 1)).real
      {t | ∃ (v u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool)),
        v.val.val = t ∧ (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
        treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
        ε * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (ordinaryRootPhysicalVisitCount u.val.val : ℝ)})
      atTop (𝓝 0) := by
  let β := actualBCMarkedRedMean
  have hβ : 0 < β ∧ β < 1 := actualBCMarkedRedMean_mem_unit
  let K := 2 / β
  have hK : 0 < K := div_pos (by norm_num) hβ.1
  let α := ε / (8 * Real.sqrt K)
  have hα : 0 < α := by dsimp [α]; positivity
  let Q (n : ℕ) := originalOrdinaryLeafConditionedArity (n + 1) (Nat.succ_pos n)
  have hWeak : Tendsto Q atTop (𝓝 actualArityRadialExcursionProbability) :=
    originalOrdinaryLeafConditionedArity_weak_limit p
  have hShift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 1) tendsto_id
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hShift
  have hLarge := (Real.tendsto_sqrt_atTop.comp hN).eventually
    (eventually_ge_atTop (12 / ε))
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hMod⟩ := weak_contour_uniform_modulus Q _ hWeak α (η / 2) hα (half_pos hη)
  have hRatio := ((originalOrdinaryMarked_leafProportion_conditioned (β / 2)
    (half_pos hβ.1)).comp hShift).eventually (Iio_mem_nhds (half_pos hη))
  have hMesh := hN.eventually (eventually_ge_atTop (2 / δ))
  filter_upwards [hMod, hRatio, hMesh, hLarge] with n hMod hRatio hMesh hLarge
  let N := n + 1
  let ν := ChildLaw.conditionedChild N
  let : IsProbabilityMeasure ν := ChildLaw.conditionedChild_probability N (Nat.succ_pos n)
  let E : Set FiniteTree :=
    {t | ∃ (v u : OrdinaryExplorationTree) (i : ℕ) (q : List (List Bool)),
      v.val.val = t ∧ (actualOrdinaryPreorderPortPaths v)[i]? = some q ∧
      treeAfter (decode t.1 t.2) q.flatten = some (decode u.val.val.1 u.val.val.2) ∧
      ε * Real.sqrt (N : ℝ) ≤ (ordinaryRootPhysicalVisitCount u.val.val : ℝ)}
  let B : Set FiniteTree := {t | β / 2 ≤ |originalOrdinaryMarkedLeafProportion t - β|}
  let M : Set Path := {f | ∃ s t : I, dist s t ≤ δ ∧ α ≤ dist (f s) (f t)}
  have hLeaf : ∀ᵐ t ∂ν, t.1.numLeaves = N := by
    unfold ν ChildLaw.conditionedChild
    exact Measure.ae_smul_measure (ae_restrict_mem (ChildLaw.measurableSet_childSize N)) _
  have hN' : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hCover : E ≤ᵐ[ν] B ∪ originalOrdinaryTreeArityPath ⁻¹' M := by
    filter_upwards [hLeaf] with t hLeaf ht
    by_cases hBad : t ∈ B
    · exact Or.inl hBad
    right
    obtain ⟨v, u, i, q, rfl, hq, hu, hWidth⟩ := ht
    let w := ordinaryMarkedWordReadout v.val.val
    obtain ⟨hI, hJump⟩ := originalOrdinaryTreeArityPath_grid_subtree_root_jump v u i q hq hu
    have hm : 0 < (w.length : ℝ) := Nat.cast_pos.mpr (by change i + 1 ≤ w.length at hI; omega)
    have hRatBad : |(N : ℝ) / w.length - β| < β / 2 := by
      change ¬ β / 2 ≤ |originalOrdinaryMarkedLeafProportion v.val.val - β| at hBad
      have h := lt_of_not_ge hBad
      change |(v.val.val.1.numLeaves : ℝ) / w.length - β| < β / 2 at h
      rwa [hLeaf] at h
    have hRat := abs_lt.mp hRatBad
    have hLo : (N : ℝ) / 2 ≤ (w.length : ℝ) := by
      have h : (N : ℝ) / w.length < 2 := by linarith only [hRat.2, hβ.2]
      have h' := (div_lt_iff₀ hm).mp h
      linarith only [h']
    have hHi : (w.length : ℝ) ≤ K * (N : ℝ) := by
      have h : β / 2 < (N : ℝ) / w.length := by linarith only [hRat.1]
      have h' := (lt_div_iff₀ hm).mp h
      have hEq : K * (N : ℝ) = (N : ℝ) / (β / 2) := by
        dsimp [K]
        field_simp [hβ.1.ne']
      rw [hEq]
      exact (le_div_iff₀ (half_pos hβ.1)).mpr (by linarith only [h'])
    let s := actualMarkedBridgeArityGridTime hI
    let t' := actualMarkedBridgeArityGridTime ((Nat.le_succ i).trans hI)
    refine ⟨s, t', ?_, ?_⟩
    · have hGrid : dist s t' = 1 / (w.length : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |((i + 1 : ℕ) : ℝ) / w.length - (i : ℝ) / w.length| = _
        rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left,
          abs_of_nonneg (by positivity)]
      rw [hGrid]
      apply (div_le_iff₀ hm).mpr
      have hNδ : (2 : ℝ) / δ ≤ (N : ℝ) := hMesh
      have hδN := (div_le_iff₀ hδ).mp hNδ
      have hM := mul_le_mul_of_nonneg_left hLo hδ.le
      linarith only [hδN, hM]
    · let d := (ordinaryRootDegreeMark (ordinaryRootReadout u.val.val).1).1
      have hD : (ordinaryRootPhysicalVisitCount u.val.val : ℝ) ≤ 4 * (d : ℝ) + 2 := by
        exact_mod_cast ordinaryRootPhysicalVisitCount_le_degree u.val.val
      have hE : 12 ≤ ε * Real.sqrt (N : ℝ) := by
        have hL : 12 / ε ≤ Real.sqrt (N : ℝ) := hLarge
        have h' := (div_le_iff₀ hε).mp hL
        linarith only [h']
      have hD' : ε / 8 * Real.sqrt (N : ℝ) ≤ (d : ℝ) - 1 :=
        by linarith only [hD, hWidth, hE]
      have hsqrt : Real.sqrt (w.length : ℝ) ≤ Real.sqrt K * Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_mul hK.le]
        exact Real.sqrt_le_sqrt hHi
      have hsqrt' : 0 < Real.sqrt (w.length : ℝ) := Real.sqrt_pos.mpr hm
      have hEq : α * (Real.sqrt K * Real.sqrt (N : ℝ)) = ε / 8 * Real.sqrt (N : ℝ) := by
        dsimp [α]
        field_simp [(Real.sqrt_pos.mpr hK).ne']
      change α ≤ dist (originalOrdinaryTreeArityPath v.val.val s)
        (originalOrdinaryTreeArityPath v.val.val t')
      rw [Real.dist_eq, hJump]
      apply (le_abs_self _).trans'
      apply (le_div_iff₀ hsqrt').mpr
      change α * Real.sqrt (w.length : ℝ) ≤ (d : ℝ) - 1
      exact (mul_le_mul_of_nonneg_left hsqrt hα.le).trans (hEq.le.trans hD')
  have hMap : ν.real (originalOrdinaryTreeArityPath ⁻¹' M) ≤ (Q n).toMeasure.real M := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.le_map_apply measurable_originalOrdinaryTreeArityPath.aemeasurable M
  have hMeasure : ν.real E ≤ ν.real (B ∪ originalOrdinaryTreeArityPath ⁻¹' M) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
  have hUnion := measureReal_union_le (μ := ν) B (originalOrdinaryTreeArityPath ⁻¹' M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ν.real E < η
  change ν.real B < η / 2 at hRatio
  change (Q n).toMeasure.real M < η / 2 at hMod
  linarith only [hMeasure, hUnion, hMap, hRatio, hMod]

end WP.V5.Brownian.BC.OrdinaryOffspring
