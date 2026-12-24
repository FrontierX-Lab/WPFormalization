import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryUniformHeightErrors

/-! The original binary entry heights and original arity path, read at
the same ordinary vertices, have vanishing error under the fixed-leaf law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

/-- At every ordinary vertex use its actual root-to-entry binary length
and the arity path on its exact original traversal grid. Their discrepancy
after the exact mean conversion vanishes uniformly on the leaf scale. -/
theorem originalHalfType_fixedLeaf_uniform_physical_arity_discrepancy_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real
      {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
        ∃ (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t).length)
          (q : List (List Bool)), (actualOrdinaryPreorderPortPaths u)[i]? = some q ∧
        ε * Real.sqrt (n : ℝ) ≤ |(q.flatten.length : ℝ) -
          (actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean) *
          (Real.sqrt ((ordinaryMarkedWordReadout t).length : ℝ) *
          originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hi.le))|})
      atTop (𝓝 0) := by
  let c := actualOrdinaryRightSiblingMean
  let scale := actualBlackMutantPhysicalLengthMean / c
  have hc : 0 < c := actualOrdinaryRightSiblingMean_pos
  let α := ε / 2
  let β := ε / (2 * (|scale| + 1))
  have hα : 0 < α := half_pos hε
  have hβ : 0 < β := by dsimp [β]; positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let A (n : ℕ) : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryRightSiblingPaths u, β * Real.sqrt (n : ℝ) ≤
      |(q.sum : ℝ) - c * (q.length : ℝ)|}
  let B (n : ℕ) : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryPreorderPortPaths u, α * Real.sqrt (n : ℝ) ≤
      |(q.flatten.length : ℝ) - actualBlackMutantPhysicalLengthMean * (q.length : ℝ)|}
  have hA := (originalHalfType_fixedLeaf_uniform_rightSibling_error_vanishes p β hβ).eventually
    (gt_mem_nhds (show 0 < δ / 2 by positivity))
  have hB := (originalHalfType_fixedLeaf_uniform_physical_height_error_vanishes p α hα).eventually
    (gt_mem_nhds (show 0 < δ / 2 by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hA, hB] with n hn ha hb
  let ν := ChildLaw.conditionedChild n
  let _ := ChildLaw.conditionedChild_probability n hn
  let D : Set FiniteTree := {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t).length)
      (q : List (List Bool)), (actualOrdinaryPreorderPortPaths u)[i]? = some q ∧
    ε * Real.sqrt (n : ℝ) ≤ |(q.flatten.length : ℝ) -
      scale * (Real.sqrt ((ordinaryMarkedWordReadout t).length : ℝ) *
      originalOrdinaryTreeArityPath t (actualMarkedBridgeArityGridTime hi.le))|}
  have hCover : D ⊆ A n ∪ B n := by
    rintro t ⟨u, rfl, i, hi, q, hq, hDiscrepancy⟩
    obtain ⟨s, hs, hGrid, hS⟩ := originalOrdinaryTreeArityPath_grid_ancestry u i hi
    obtain ⟨r, hr, hQ, _⟩ := actualOrdinaryMarkedWordReadout_physical_entry_height u i hi
    have heq : r = q := Option.some.inj (hr.symm.trans hq)
    subst r
    have hD : q.length = s.length := hQ.trans hS.symm
    have hsMem := List.mem_iff_getElem?.mpr ⟨i, hs⟩
    have hqMem := List.mem_iff_getElem?.mpr ⟨i, hq⟩
    by_contra! hNone
    have hSmallB : |(q.flatten.length : ℝ) -
        actualBlackMutantPhysicalLengthMean * (q.length : ℝ)| < α * Real.sqrt (n : ℝ) :=
      lt_of_not_ge (fun h => hNone (Or.inr ⟨u,rfl,q,hqMem,h⟩))
    have hSmallA : |(s.sum : ℝ) - c * (s.length : ℝ)| < β * Real.sqrt (n : ℝ) :=
      lt_of_not_ge (fun h => hNone (Or.inl ⟨u,rfl,s,hsMem,h⟩))
    have hR : 0 < Real.sqrt ((ordinaryMarkedWordReadout u.val.val).length : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.zero_lt_of_lt hi))
    let R := Real.sqrt ((ordinaryMarkedWordReadout u.val.val).length : ℝ)
    have hMul : R * (R⁻¹ * (s.sum : ℝ)) = (s.sum : ℝ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    rw [hGrid] at hDiscrepancy
    change ε * Real.sqrt (n : ℝ) ≤
      |(q.flatten.length : ℝ) - scale * (R * (R⁻¹ * (s.sum : ℝ)))| at hDiscrepancy
    rw [hMul] at hDiscrepancy
    have hIdentity : (q.flatten.length : ℝ) - scale * (s.sum : ℝ) =
        ((q.flatten.length : ℝ) - actualBlackMutantPhysicalLengthMean * (q.length : ℝ)) -
          scale * ((s.sum : ℝ) - c * (s.length : ℝ)) := by
      rw [hD]
      dsimp [scale]
      field_simp [hc.ne']
      ring
    have hβscale : |scale| * (β * Real.sqrt (n : ℝ)) ≤ (ε / 2) * Real.sqrt (n : ℝ) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      dsimp [β]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2 * (|scale| + 1))).2
      nlinarith [abs_nonneg scale]
    rw [hIdentity] at hDiscrepancy
    have hTerm := (mul_le_mul_of_nonneg_left hSmallA.le (abs_nonneg scale)).trans hβscale
    have hTri := norm_sub_le
      ((q.flatten.length : ℝ) - actualBlackMutantPhysicalLengthMean * (q.length : ℝ))
      (scale * ((s.sum : ℝ) - c * (s.length : ℝ)))
    simp only [Real.norm_eq_abs, abs_mul] at hTri
    dsimp [α] at hSmallB
    linarith
  have hBound := measureReal_mono (μ := ν) hCover
  have hUnion := measureReal_union_le (μ := ν) (A n) (B n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ν.real D < δ
  change ν.real (A n) < δ / 2 at ha
  change ν.real (B n) < δ / 2 at hb
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
