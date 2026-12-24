import Papers.WP.Proof.RandomGeometry.V5BCNative.CutReconstruction.Support
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.Window

/-! Literal identification of the numerically recorded earliest event with
the original lambda-quadratic Code CutPair stopping variable. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutLiteralSupport
open Common FixedCutProduct FirstHalfFactor FirstCut VertexRoot
open WP.V5.Brownian.BC.Geometry

/-- Exact actual geometric cut at the recorded position; closed half-angle
faces and both Bool conventions are the original ones. -/
theorem earliestCutEvent_iff_literal_first (w : Spine 0) (i : ℕ) :
    w.val∈earliestCutEvent i ↔ firstLiteralSpineCut w=(i : ℕ∞) := by
  constructor
  · intro hw
    apply le_antisymm
    · unfold firstLiteralSpineCut
      exact (iInf_le _ i).trans_eq
        (ite_eq_left ((spineCutPair_iff w i).mpr ⟨hw.2.1,hw.2.2⟩))
    · apply (firstLiteralSpineCut_ge_iff w i).mpr
      intro j hj hc
      exact (hw.1 j hj) ((spineCutPair_iff w j).mp hc)
  · intro hi
    have hprev := (firstLiteralSpineCut_ge_iff w i).mp hi.ge
    have hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
        (spineVertex w (i+1)) 0 := by
      by_contra hn
      have hnew : (i+1 : ℕ∞)≤firstLiteralSpineCut w := by
        apply (firstLiteralSpineCut_ge_iff w (i+1)).mpr
        intro j hj
        by_cases hji : j < i
        · exact hprev j hji
        · have he : j=i := by omega
          simpa only [he] using hn
      rw [hi] at hnew
      have hbad : i+1 ≤ i := by exact_mod_cast hnew
      omega
    refine ⟨?_,(spineCutPair_iff w i).mp hc⟩
    intro j hj hcut
    exact hprev j hj ((spineCutPair_iff w j).mpr hcut)

end WP.V5.Brownian.BC.CutLiteralSupport
