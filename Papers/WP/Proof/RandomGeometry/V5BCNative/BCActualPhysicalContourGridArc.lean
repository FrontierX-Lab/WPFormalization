import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourIntervalMinimum

/-! Exact real-time contour minima between physical grid corners are
determined by the original paired edge visits. -/

noncomputable section

set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

/-- Between two original contour grid times, the continuous minimum
height equals exactly the number of edges open at both endpoints. -/
theorem contourHeightAt_infOn_grid (T : AngleTree) {s t : ℕ}
    (hst : s ≤ t) (ht : t ≤ (contourEdgeVisits T).length) :
    sInf (contourHeightAt T '' Icc (s : ℝ) (t : ℝ)) =
      (((contourGridOpenEdges T s) ∩ (contourGridOpenEdges T t)).card : ℝ) := by
  let a := fun p : List Bool => (contourEdgeVisits T).idxOf (p,true)
  let b := fun p : List Bool => (contourEdgeVisits T).idxOf (p,false)
  let E := contourAddresses T
  let A := Icc (s : ℝ) (t : ℝ)
  let M := (((contourGridOpenEdges T s) ∩ (contourGridOpenEdges T t)).card : ℝ)
  have hNested (p : List Bool) (hp : p ∈ E) (q : List Bool) (hq : q ∈ E)
      (hA : a p < a q) (hB : a q ≤ b p) : b q ≤ b p :=
    contourEdgeVisits_entry_return_nested T hp hq hA.le hB
  obtain ⟨u,hs,hu,hMin⟩ := openContourIntervals_grid_minimum E a b hNested hst
  have hMin' : contourGridOpenEdges T u =
      (contourGridOpenEdges T s) ∩ (contourGridOpenEdges T t) := hMin
  have hValue : contourHeightAt T (u : ℝ) = M := by rw [contourHeightAt_grid_eq_openEdges,hMin']
  have hWitness : M ∈ contourHeightAt T '' A :=
    ⟨u,⟨Nat.cast_le.mpr hs,Nat.cast_le.mpr hu⟩,hValue⟩
  have hCompact : IsCompact (contourHeightAt T '' A) :=
    isCompact_Icc.image (continuous_contourHeightAt T)
  refine le_antisymm (csInf_le hCompact.bddBelow hWitness) (le_csInf ⟨M,hWitness⟩ ?_)
  rintro y ⟨x,hx,rfl⟩
  apply contourHeightAt_ge_of_grid T ht hx
  intro j hsj hjt
  rw [contourHeightAt_grid_eq_openEdges]
  exact Nat.cast_le.mpr (Finset.card_le_card (openContourIntervals_inter_subset E a b hsj hjt))

/-- The original unscaled physical walk is a nonnegative unit-clock
bridge with both endpoints at its actual incoming physical leaf. -/
theorem finiteContourHeightPath_rooted (t : FiniteTree) :
    finiteContourHeightPath t 0 = 0 ∧ finiteContourHeightPath t 1 = 0 ∧
      ∀ x : I, 0 ≤ finiteContourHeightPath t x := by
  let T := decode t.1 t.2
  let D := (contourEdgeVisits T).length
  have hZero : contourGridOpenEdges T 0 = ∅ := by
    simp [contourGridOpenEdges]
  have hEnd : contourGridOpenEdges T D = ∅ := by
    ext p
    simp only [contourGridOpenEdges,Finset.mem_filter,Finset.notMem_empty,iff_false]
    rintro ⟨hp,_,he⟩
    exact (Nat.not_lt_of_ge he) (contourIdxOf_lt hp false)
  have hGrid₀ : contourHeightAt T 0 = 0 := by
    have h := contourHeightAt_grid_eq_openEdges T 0
    simpa [hZero] using h
  have hGrid₁ : contourHeightAt T D = 0 := by
    rw [contourHeightAt_grid_eq_openEdges,hEnd,Finset.card_empty,Nat.cast_zero]
  refine ⟨?_,?_,?_⟩
  · change contourHeightAt T ((D : ℝ) * 0) = 0
    simpa only [mul_zero] using hGrid₀
  · change contourHeightAt T ((D : ℝ) * 1) = 0
    simpa only [mul_one] using hGrid₁
  · intro x
    change 0 ≤ contourHeightAt T ((D : ℝ) * (x : ℝ))
    refine contourHeightAt_ge_of_grid T (s := 0) (t := D) le_rfl
      ⟨by
        simpa only [Nat.cast_zero] using mul_nonneg (Nat.cast_nonneg D) x.property.1,?_⟩
      (fun j _ _ => ?_)
    · simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left x.property.2 (Nat.cast_nonneg D))
    · rw [contourHeightAt_grid_eq_openEdges]
      exact Nat.cast_nonneg _

end WP.V5.Brownian.BC
