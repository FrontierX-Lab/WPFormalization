import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterTube
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

open Set

/-- At the selected scale the central unit disk escapes every chart, while
every disk of radius one half in a prescribed larger region is small. -/
theorem recenter {ι : Type} (U : ι → Set ℂ) (N : ℝ) (hN : 1 ≤ N)
    (hc : closedBall (0 : ℂ) 1 ⊆ ⋃ i, interior (U i))
    {a : ℝ} (ha : 0 < a) (hN' : N * a < 1)
    (he : ∀ i, ¬ ball (0 : ℂ) a ⊆ U i) :
    ∃ (x : ℂ) (r : ℝ), 0 < r ∧ ‖x‖ + N * r < 1 ∧
      (∀ i, ¬ ball x r ⊆ U i) ∧
      ∀ y ∈ ball x (N * r / 2), ∃ i, ball y (r / 2) ⊆ U i := by
  let B := {s : ℝ | 0 < s ∧ ∃ z : ℂ, ‖z‖ + N * s < 1 ∧ ∀ i, ¬ ball z s ⊆ U i}
  have hB : B.Nonempty := ⟨a,ha,0,by simpa using hN',he⟩
  obtain ⟨d,hd,hd'⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _)
    (fun _ => isOpen_interior) hc
  have hlo : d ∈ lowerBounds B := by
    rintro s ⟨hs,z,hz,hz'⟩
    have hns : 0 ≤ N * s := mul_nonneg (by linarith) hs.le
    obtain ⟨i,hi⟩ := hd' z (mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
    exact le_of_not_gt fun h => hz' i ((ball_subset_ball h.le).trans
      (hi.trans interior_subset))
  have hpos : 0 < sInf B := hd.trans_le (le_csInf hB hlo)
  obtain ⟨r,⟨hr,x,hx,hx'⟩,hl⟩ := exists_lt_of_csInf_lt hB
    (show sInf B < 2 * sInf B by linarith)
  refine ⟨x,r,hr,hx,hx',?_⟩
  intro y hy
  by_contra! hn
  have he' : ‖y‖ ≤ dist y x + ‖x‖ := by
    simpa using dist_triangle y x 0
  have hb : r / 2 ∈ B := ⟨by positivity,y,by
    rw [mem_ball] at hy
    linarith, hn⟩
  exact (not_le.mpr (show r / 2 < sInf B by linarith)) (csInf_le ⟨d,hlo⟩ hb)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
