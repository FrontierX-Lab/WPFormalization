import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourFirstRoot
import Mathlib.Data.Finset.Sort

/-! Move the root around any finite set of actual contour times while
retaining the tags of all the tree distances. -/

noncomputable section
set_option autoImplicit false

open Set Finset MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

private theorem relativeContourTime_le_of_next (n : ℕ) (a : Fin (n + 3) → I)
    (ha : StrictMono a) (hBound : ∀ j, (a j : ℝ) < 1)
    (k : Fin (n + 2)) (j : Fin (n + 3)) (hj : j ≠ k.castSucc) :
    relativeContourTime (a k.castSucc) (a k.succ) ≤ relativeContourTime (a k.castSucc) (a j) := by
  have hDiff (p q : Fin (n + 3)) : (a p : ℝ) - a q < 1 :=
    (sub_le_self _ (a q).property.1).trans_lt (hBound p)
  change (relativeContourTime (a k.castSucc) (a k.succ) : ℝ) ≤
    (relativeContourTime (a k.castSucc) (a j) : ℝ)
  rw [relativeContourTime_of_le (ha.monotone Fin.castSucc_lt_succ.le) (hDiff _ _)]
  by_cases h : j < k.castSucc
  · rw [relativeContourTime_of_lt (ha h) (hDiff _ _)]
    linarith only [hBound k.succ, (a j).property.1]
  · have hBefore : k.castSucc ≤ j := le_of_not_gt h
    have hNext : k.succ ≤ j := by
      have hStrict := lt_of_le_of_ne hBefore (Ne.symm hj)
      change k.val < j.val at hStrict
      change k.val + 1 ≤ j.val
      omega
    rw [relativeContourTime_of_le (ha.monotone hBefore) (hDiff _ _)]
    exact sub_le_sub_right (show (a k.succ : ℝ) ≤ a j from ha.monotone hNext) _

private theorem normalizedExcursionRadialBridgeLaw_nextRoot_distances (n : ℕ)
    (a : Fin (n + 3) → I) (ha : StrictMono a) (hBound : ∀ j, (a j : ℝ) < 1)
    (k : Fin (n + 2)) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (relativeContourTime (a k.castSucc) ∘ a)) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (relativeContourTime (a k.succ) ∘ a)) := by
  classical
  let phases := relativeContourTime (a k.castSucc) ∘ a
  have hInjective : Function.Injective phases := by
    intro i j h
    exact ha.injective (relativeContourTime_inj (hBound i) (hBound j) h)
  let U := Finset.univ.image phases
  have hCard : U.card = n + 3 := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ hInjective, Finset.card_univ, Fintype.card_fin]
  let sorted := U.orderEmbOfFin hCard
  let ind (j : Fin (n + 3)) : Fin (n + 3) :=
    (U.orderIsoOfFin hCard).symm ⟨phases j, Finset.mem_image_of_mem phases (Finset.mem_univ _)⟩
  have hInd (j : Fin (n + 3)) : sorted (ind j) = phases j := by
    change ((U.orderIsoOfFin hCard) ((U.orderIsoOfFin hCard).symm _)).val = _
    rw [OrderIso.apply_symm_apply]
  have hRepresent (i : Fin (n + 3)) : ∃ j, sorted i = phases j := by
    have hMem := U.orderEmbOfFin_mem hCard i
    rcases Finset.mem_image.mp hMem with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  have hZero : sorted 0 = 0 := by
    have h := hInd k.castSucc
    change sorted (ind k.castSucc) = relativeContourTime (a k.castSucc) (a k.castSucc) at h
    rw [relativeContourTime_self] at h
    exact le_antisymm ((sorted.monotone (Fin.zero_le _)).trans h.le)
      (show (0 : ℝ) ≤ (sorted 0 : ℝ) from (sorted 0).property.1)
  have hFirstPositive : (0 : I) < sorted ((0 : Fin (n + 2)).succ) := by
    rw [← hZero]
    exact sorted.strictMono (Fin.succ_pos _)
  have hFirst : sorted ((0 : Fin (n + 2)).succ) = phases k.succ := by
    obtain ⟨j, hj⟩ := hRepresent ((0 : Fin (n + 2)).succ)
    have hjne : j ≠ k.castSucc := by
      intro h
      subst j
      change sorted ((0 : Fin (n + 2)).succ) =
        relativeContourTime (a k.castSucc) (a k.castSucc) at hj
      rw [relativeContourTime_self] at hj
      exact hFirstPositive.ne' hj
    apply le_antisymm
    · have hIndex : (0 : Fin (n + 2)).succ ≤ ind k.succ := by
        have hNe : ind k.succ ≠ 0 := by
          intro h
          have hValue := hInd k.succ
          rw [h, hZero] at hValue
          have hSame : phases k.castSucc = phases k.succ :=
            (relativeContourTime_self (a k.castSucc)).trans hValue
          exact Fin.castSucc_lt_succ.ne (hInjective hSame)
        change (0 : ℕ) + 1 ≤ (ind k.succ).val
        exact Nat.pos_of_ne_zero fun h => hNe (Fin.ext h)
      exact (sorted.monotone hIndex).trans (hInd k.succ).le
    · rw [hj]
      exact relativeContourTime_le_of_next n a ha hBound k j hjne
  let b (j : Fin (n + 2)) : I := sorted j.succ
  have hb : StrictMono b := sorted.strictMono.comp (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
  have hB0 : b 0 = phases k.succ := hFirst
  have hLast : (b (Fin.last (n + 1)) : ℝ) < 1 := by
    obtain ⟨j, hj⟩ := hRepresent (Fin.last (n + 1)).succ
    change ((sorted (Fin.last (n + 1)).succ : I) : ℝ) < 1
    rw [hj]
    exact relativeContourTime_lt_one _ _
  have hRead : rootedContourGridTimes n b = sorted := by
    funext j
    exact Fin.cases hZero.symm (fun _ => rfl) j
  have hOld : rootedContourGridTimes n b ∘ ind = phases := by
    rw [hRead]
    exact funext hInd
  have hNew : relativeContourTime (b 0) ∘ phases = relativeContourTime (a k.succ) ∘ a := by
    rw [hB0]
    funext j
    exact relativeContourTime_relative (a k.castSucc) (a k.succ) (a j)
  simpa only [hOld, hNew] using
    normalizedExcursionRadialBridgeLaw_firstRoot_distances n b hb hFirstPositive hLast ind

/-- The original tagged tree metric law is unchanged by rooting at any
member of a strictly ordered finite set containing the original root. -/
theorem normalizedExcursionRadialBridgeLaw_allRoots_distances (n : ℕ)
    (a : Fin (n + 3) → I) (ha : StrictMono a) (ha₀ : a 0 = 0)
    (hBound : ∀ j, (a j : ℝ) < 1) (k : Fin (n + 3)) :
    normalizedExcursionRadialBridgeLaw.toMeasure.map (contourDistanceMatrix a) =
      normalizedExcursionRadialBridgeLaw.toMeasure.map
        (contourDistanceMatrix (relativeContourTime (a k) ∘ a)) := by
  induction k using Fin.induction with
  | zero =>
    have h : relativeContourTime (a 0) ∘ a = a := by
      rw [ha₀]
      funext j
      exact relativeContourTime_zero (hBound j)
    rw [h]
  | succ k ih =>
    exact ih.trans
      (normalizedExcursionRadialBridgeLaw_nextRoot_distances n a ha hBound k)

end WP.V5.Brownian.MeasuredReroot
