import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.ContourGridAnchorRotation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity

/-! The exact product of physical gap weights on an arbitrary
ordered finite contour grid, with its boundary gaps. -/

noncomputable section
set_option autoImplicit false

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.MeasuredReroot

/-- The gaps from the root, between anchors, and back to the same
root each use the density for their original physical time length. -/
def contourGridGapWeight (n : ℕ) (s : ℝ≥0) (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0)
    (p : ContourGridAnchorData n) : ℝ≥0∞ :=
  ENNReal.ofReal (contourGapDensity s p.1) *
    (∏ i : Fin (n + 1),
      ENNReal.ofReal (contourGapDensity (Δ i) (contourGridInteriorGapDistances n p i))) *
    ENNReal.ofReal (contourGapDensity u (p.2.1 (Fin.last n)))

/-- Rerooting at the first interior anchor moves the first physical
duration to the end of the list of gaps. -/
def rotateContourGridDurations (n : ℕ) (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0) :
    Fin (n + 1) → ℝ≥0 :=
  Fin.snoc (fun i => Δ i.succ) u

/-- On the complete grid the exact density product is invariant
under the joint cyclic change of the data and physical durations. -/
theorem contourGridGapWeight_rotate (n : ℕ) (s : ℝ≥0) (Δ : Fin (n + 1) → ℝ≥0) (u : ℝ≥0)
    (p : ContourGridAnchorData n) :
    contourGridGapWeight n (Δ 0) (rotateContourGridDurations n Δ u) s
        (rotateContourGridAnchors n p) = contourGridGapWeight n s Δ u p := by
  let q := rotateContourGridAnchors n p
  let R := rotateContourGridDurations n Δ u
  let A (i : Fin (n + 1)) :=
    ENNReal.ofReal (contourGapDensity (R i) (contourGridInteriorGapDistances n q i))
  let B (i : Fin (n + 1)) :=
    ENNReal.ofReal (contourGapDensity (Δ i) (contourGridInteriorGapDistances n p i))
  have hFirst : ENNReal.ofReal (contourGapDensity (Δ 0) q.1) = B 0 := by
    unfold B q
    rw [rotateContourGridAnchors_first_gap]
  have hLast : q.2.1 (Fin.last n) = p.1 := by
    have h := rotateContourGridAnchors_height_last n p
    rw [← Fin.succ_last] at h
    exact h
  have hMid (i : Fin n) : A i.castSucc = B i.succ := by
    unfold A B R rotateContourGridDurations
    rw [Fin.snoc_castSucc, rotateContourGridAnchors_interior_gap]
  have hEnd : A (Fin.last n) = ENNReal.ofReal (contourGapDensity u (p.2.1 (Fin.last n))) := by
    unfold A R rotateContourGridDurations
    rw [Fin.snoc_last, rotateContourGridAnchors_last_interior_gap]
  have hProd : (∏ i : Fin (n + 1), A i) =
      (∏ i : Fin n, B i.succ) * ENNReal.ofReal (contourGapDensity u (p.2.1 (Fin.last n))) := by
    rw [Fin.prod_univ_castSucc, hEnd]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hMid i
  change ENNReal.ofReal (contourGapDensity (Δ 0) q.1) * (∏ i, A i) *
      ENNReal.ofReal (contourGapDensity s (q.2.1 (Fin.last n))) =
    ENNReal.ofReal (contourGapDensity s p.1) * (∏ i, B i) *
      ENNReal.ofReal (contourGapDensity u (p.2.1 (Fin.last n)))
  rw [hFirst, hLast, hProd, Fin.prod_univ_succ B]
  ac_rfl

end WP.V5.Brownian.MeasuredReroot
