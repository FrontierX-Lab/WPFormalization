import Papers.WP.Proof.External.Classical.ActualGaugeSectionLength

/-! Two sections without a common zero give compatible cutoffs for
flattening connections on the original line frames. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L M : OpenComplexLineFrames C}

namespace OpenLineSection

variable (s : OpenLineSection L) (t : OpenLineSection M)
    {J K : Type} [Fintype J] [Fintype K] (P : OpenComplexLinePartition L J)
    (Q : OpenComplexLinePartition M K)
    (h : ∀ i x, x ∈ C.chart i → s.coord i x ≠ 0 ∨ t.coord i x ≠ 0)

include h in
theorem sum_size_pos {i : I} {x : E} (hx : x ∈ C.chart i) :
    0 < s.size P i x + t.size Q i x := by
  rcases h i x hx with hs | ht
  · exact add_pos_of_pos_of_nonneg (s.size_pos P hx hs) (t.size_nonneg Q i x)
  · exact add_pos_of_nonneg_of_pos (s.size_nonneg P i x) (t.size_pos Q hx ht)

def ratio (i : I) (x : E) : ℝ :=
  4 * (s.size P i x / (s.size P i x + t.size Q i x)) - 1

include h in
theorem ratio_smooth (i : I) : ContDiffOn ℝ ∞ (s.ratio t P Q i) (C.chart i) :=
  (contDiffOn_const.mul ((s.size_smooth P i).div
    ((s.size_smooth P i).add (t.size_smooth Q i))
    (fun _ hx => (s.sum_size_pos t P Q h hx).ne'))).sub contDiffOn_const

def cutoff : LineTrivializationCutoff L where
  U i := C.chart i ∩ (s.coord i) ⁻¹' {0}ᶜ
  isOpen i := (s.smooth i).continuousOn.isOpen_inter_preimage (C.chartOpen i)
    isClosed_singleton.isOpen_compl
  scalar i x := (s.coord i x)⁻¹
  smooth i := ((s.smooth i).mono Set.inter_subset_left).inv (fun _ hx => hx.2)
  nonzero _ _ hx := inv_ne_zero hx.2
  transition a x hx _ _ := by
    rw [← s.transform a x hx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (L.nonzero a x hx), one_mul]
  weight i x := Real.smoothTransition (s.ratio t P Q i x)
  regular i := Real.smoothTransition.contDiff.comp_contDiffOn (s.ratio_smooth t P Q h i)
  supported i x hx hn := by
    have hz : s.coord i x = 0 := by
      by_contra hne
      exact hn ⟨hx, hne⟩
    have hneg : s.ratio t P Q i x < 0 := by
      simp [ratio, s.size_zero P hz]
    have hc := (s.ratio_smooth t P Q h i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
    filter_upwards [hc.eventually (gt_mem_nhds hneg)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  agrees a x hx := by
    simp only [ratio, s.size_transform P a x hx, t.size_transform Q a x hx]

include h in
theorem cutoff_eq_one {i : I} {x : E} (hx : x ∈ C.chart i)
    (hle : t.size Q i x ≤ s.size P i x) : (s.cutoff t P Q h).weight i x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold ratio
  have hp := s.sum_size_pos t P Q h hx
  have he : 1 / 2 ≤ s.size P i x / (s.size P i x + t.size Q i x) :=
    (le_div_iff₀ hp).mpr (by linarith)
  linarith

end OpenLineSection

end WP.Geometry.Cohomology
