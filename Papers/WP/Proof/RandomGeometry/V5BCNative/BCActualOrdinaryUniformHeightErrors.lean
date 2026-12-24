import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryDepthTight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalFixedSize

/-! Depth tightness removes the cutoff from both original ancestry
concentration results at the actual fixed-leaf law. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private abbrev Path := C(Icc (0 : ℝ) 1, ℝ)

private def depthLarge (K : ℝ) (n : ℕ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ q ∈ actualOrdinaryRightSiblingPaths u, K * Real.sqrt (n : ℝ) ≤ (q.length : ℝ)}

private theorem uniform_of_depth_cut (p : ProbabilityMeasure Path)
    (E : ℕ → Set FiniteTree) (B : ℕ → ℕ → Set FiniteTree)
    (hCover : ∀ (n H : ℕ) (K : ℝ), K * Real.sqrt (n : ℝ) ≤ (H : ℝ) →
      E n ⊆ depthLarge K n ∪ B n H)
    (hCut : ∀ (K : ℝ), 0 ≤ K → ∀ H : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, (H n : ℝ) ≤ K * Real.sqrt (n : ℝ)) →
      Tendsto (fun n : ℕ => (fixedSizeTreeMeasure (Real.pi / 2) n).real (B n (H n)))
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real (E n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨K, hK, hTight⟩ := originalHalfType_fixedLeaf_ordinaryDepth_tight p (δ / 2) (by positivity)
  let H (n : ℕ) := ⌈K * Real.sqrt (n : ℝ)⌉₊
  have hH : ∀ᶠ n : ℕ in atTop, (H n : ℝ) ≤ (K + 1) * Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hSqrt : 1 ≤ Real.sqrt (n : ℝ) := by
      have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt h
    have h := Nat.ceil_lt_add_one (show 0 ≤ K * Real.sqrt (n : ℝ) by positivity)
    change (H n : ℝ) < K * Real.sqrt (n : ℝ) + 1 at h
    nlinarith
  have hLocal := (hCut (K + 1) (by positivity) H hH).eventually
    (gt_mem_nhds (show 0 < δ / 2 by positivity))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hTight, hLocal]
    with n hn hnTight hnLocal
  let ν := ChildLaw.conditionedChild n
  let _ := ChildLaw.conditionedChild_probability n hn
  have h1 : ν.real (depthLarge K n) ≤ δ / 2 := hnTight
  have h2 : ν.real (B n (H n)) < δ / 2 := by
    change (ChildLaw.conditionedChild n).real (B n (H n)) < δ / 2
    rw [ChildLaw.conditionedChild_eq_fixedSize n hn]
    exact hnLocal
  have h := measureReal_mono (μ := ν) (hCover n (H n) K (Nat.le_ceil _))
  have h' := measureReal_union_le (μ := ν) (depthLarge K n) (B n (H n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change ν.real (E n) < δ
  linarith

/-- Uniform over the original ordinary tree, the arity prefix discrepancy
from the mean right-sibling count times depth is negligible at the
square-root scale for actual fixed leaf count. -/
theorem originalHalfType_fixedLeaf_uniform_rightSibling_error_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real
      {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
        ∃ q ∈ actualOrdinaryRightSiblingPaths u, ε * Real.sqrt (n : ℝ) ≤
          |(q.sum : ℝ) - actualOrdinaryRightSiblingMean * (q.length : ℝ)|})
      atTop (𝓝 0) := by
  apply uniform_of_depth_cut p _
    (fun n H => actualOrdinaryRightSiblingErrorBelow H (ε * Real.sqrt (n : ℝ)))
  · intro n H K hKH t ht
    obtain ⟨u, rfl, q, hq, herr⟩ := ht
    by_cases h : K * Real.sqrt (n : ℝ) ≤ (q.length : ℝ)
    · exact Or.inl ⟨u,rfl,q,hq,h⟩
    · exact Or.inr ⟨u,rfl,q,hq,Nat.cast_le.mp ((le_of_not_ge h).trans hKH),herr⟩
  · intro K hK H hH
    exact originalHalfType_fixedSize_rightSiblingErrorBelow_vanishes K ε hK hε H hH

/-- Uniform over the original physical ancestry of the genuine ordinary
vertices, binary length differs from its mean times depth by
negligible probability on the square-root leaf scale. -/
theorem originalHalfType_fixedLeaf_uniform_physical_height_error_vanishes
    (p : ProbabilityMeasure Path) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ChildLaw.conditionedChild n).real
      {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
        ∃ q ∈ actualOrdinaryPreorderPortPaths u, ε * Real.sqrt (n : ℝ) ≤
          |(q.flatten.length : ℝ) - actualBlackMutantPhysicalLengthMean * (q.length : ℝ)|})
      atTop (𝓝 0) := by
  apply uniform_of_depth_cut p _
    (fun n H => actualOrdinaryPhysicalHeightErrorBelow H (ε * Real.sqrt (n : ℝ)))
  · intro n H K hKH t ht
    obtain ⟨u, rfl, q, hq, herr⟩ := ht
    by_cases h : K * Real.sqrt (n : ℝ) ≤ (q.length : ℝ)
    · have hMem : q.length ∈ (actualOrdinaryPreorderPortPaths u).map List.length :=
        List.mem_map.mpr ⟨q,hq,rfl⟩
      rw [actualOrdinaryPreorderPortPaths_map_length,
        ← actualOrdinaryRightSiblingPaths_map_length] at hMem
      obtain ⟨r,hr,hlen⟩ := List.mem_map.mp hMem
      exact Or.inl ⟨u,rfl,r,hr,by simpa only [hlen] using h⟩
    · exact Or.inr ⟨u,rfl,q,hq,Nat.cast_le.mp ((le_of_not_ge h).trans hKH),herr⟩
  · intro K hK H hH
    exact originalHalfType_fixedSize_physicalHeightErrorBelow_vanishes K ε hK hε H hH

end WP.V5.Brownian.BC.OrdinaryOffspring
