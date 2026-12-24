import Papers.WP.Proof.Local.ConformalWitness.ThinTubes.InteriorTube
import Mathlib.Analysis.Convex.PathConnected

/-! Genuine transverse rectangles and their two connected sides in the
original complex Klein coordinates. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.ThinTubes

open WP.V5.Local.ConformalWitness.BasedLoops

/-- The transverse plane coordinate map for the actual nonzero chord vector. -/
def planeCoordinates (v : ℂ) (hv : v ≠ 0) : (ℝ × ℝ) ≃ₜ ℂ :=
  Complex.equivRealProdCLM.symm.toHomeomorph.trans (Homeomorph.mulRight₀ v hv)

theorem planeCoordinates_apply (v : ℂ) (hv : v ≠ 0) (x y : ℝ) :
    planeCoordinates v hv (x, y) = ((x : ℂ) + (y : ℂ) * Complex.I) * v := by
  change Complex.equivRealProdCLM.symm (x, y) * v = _
  rw [Complex.equivRealProdCLM_symm_apply]

theorem planeCoordinates_zero (v : ℂ) (hv : v ≠ 0) (x : ℝ) :
    planeCoordinates v hv (x, 0) = x • v := by
  simp [planeCoordinates_apply, Complex.real_smul]

theorem planeCoordinates_cross (v : ℂ) (hv : v ≠ 0) (x y : ℝ) :
    complexCross v (planeCoordinates v hv (x, y)) = y * Complex.normSq v := by
  simp only [planeCoordinates_apply, complexCross, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

/-- A uniform actual thin rectangle lies in every open neighborhood of the
compact original straight chord interval. No chosen widths are assumed. -/
theorem exists_uniform_rectangle (v : ℂ) (hv : v ≠ 0) (s t : ℝ)
    (U : Set ℂ) (hU : IsOpen U) (hKU : (fun x : ℝ => x • v) '' Icc s t ⊆ U) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ x ∈ Icc s t, ∀ y : ℝ, |y| < eps →
      planeCoordinates v hv (x, y) ∈ U := by
  let E := planeCoordinates v hv
  have hn : IsOpen (E ⁻¹' U) := hU.preimage E.continuous
  have hprod : Icc s t ×ˢ ({0} : Set ℝ) ⊆ E ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := mem_singleton_iff.mp hy
    subst y
    change planeCoordinates v hv (x, 0) ∈ U
    rw [planeCoordinates_zero]
    exact hKU ⟨x, hx, rfl⟩
  obtain ⟨A, B, _, hB, hKA, h0B, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hn hprod
  obtain ⟨eps, heps, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (h0B (mem_singleton 0)))
  refine ⟨eps, heps, ?_⟩
  intro x hx y hy
  exact hAB ⟨hKA hx, hball (by simpa [Metric.mem_ball, Real.dist_eq] using hy)⟩

/-- Both genuine sides are nonempty path-connected images of convex
rectangles. The coordinates are the same original transverse plane map. -/
theorem rectangle_halves_pathConnected (v : ℂ) (hv : v ≠ 0) {s t eps : ℝ}
    (hst : s < t) (heps : 0 < eps) :
    IsPathConnected (planeCoordinates v hv '' (Ioo s t ×ˢ Ioo 0 eps)) ∧
      IsPathConnected (planeCoordinates v hv '' (Ioo s t ×ˢ Ioo (-eps) 0)) := by
  have hbase : IsPathConnected (Ioo s t) :=
    (convex_Ioo s t : Convex ℝ (Ioo s t)).isPathConnected (nonempty_Ioo.mpr hst)
  have hpos : IsPathConnected (Ioo 0 eps) :=
    (convex_Ioo 0 eps : Convex ℝ (Ioo 0 eps)).isPathConnected (nonempty_Ioo.mpr heps)
  have hneg : IsPathConnected (Ioo (-eps) 0) :=
    (convex_Ioo (-eps) 0 : Convex ℝ (Ioo (-eps) 0)).isPathConnected
      (nonempty_Ioo.mpr (neg_neg_of_pos heps))
  exact ⟨(hbase.prod hpos).image (planeCoordinates v hv).continuous,
    (hbase.prod hneg).image (planeCoordinates v hv).continuous⟩

/-- The two sides carry the actual signed-cross test, not an orientation tag. -/
theorem planeCoordinates_side (v : ℂ) (hv : v ≠ 0) (x y : ℝ) :
    (0 < complexCross v (planeCoordinates v hv (x, y)) ↔ 0 < y) ∧
      (complexCross v (planeCoordinates v hv (x, y)) < 0 ↔ y < 0) := by
  have hn : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  rw [planeCoordinates_cross]
  refine ⟨mul_pos_iff_of_pos_right hn, ?_⟩
  constructor
  · intro h
    by_contra hy
    exact not_le_of_gt h (mul_nonneg (le_of_not_gt hy) hn.le)
  · intro hy
    exact mul_neg_of_neg_of_pos hy hn

end WP.V5.Local.ConformalWitness.ThinTubes
