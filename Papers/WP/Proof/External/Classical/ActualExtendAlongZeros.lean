import Papers.WP.Proof.External.Classical.ActualCompactSectionBound

/-! Extend a trivialization near the divisor to a smooth section that stays
nonvanishing on the divisor, using the original integration supports. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    {L M : OpenComplexLineFrames C}

namespace SectionAlongZeros

variable {s : OpenLineSection L} (t : SectionAlongZeros s M)
    {J : Type} [Fintype J] (P : OpenComplexLinePartition L J)

include P in
theorem exists_extension [Finite I] (R : OpenAtlasIntegralCutoff C) (hr : R.Covers) :
    ∃ u : OpenLineSection M, ∀ i x, x ∈ C.chart i → s.coord i x = 0 →
      u.coord i x = t.coord i x := by
  obtain ⟨ε, hε, h⟩ := t.exists_bound P R hr
  let r : I → RealChartPoint d → ℝ := fun i x => 1 - (2 / ε) * s.size P i x
  let w : I → RealChartPoint d → ℝ := fun i x => Real.smoothTransition (r i x)
  have hd (i : I) : ContDiffOn ℝ ∞ (r i) (C.chart i) :=
    contDiffOn_const.sub (contDiffOn_const.mul (s.size_smooth P i))
  have hw (i : I) : ContDiffOn ℝ ∞ (w i) (C.chart i) :=
    Real.smoothTransition.contDiff.comp_contDiffOn (hd i)
  have hz (i : I) (x : RealChartPoint d) (hx : x ∈ C.chart i) (hn : x ∉ t.U i) :
      w i =ᶠ[𝓝 x] 0 := by
    have hneg : r i x < 0 := by
      have hb := mul_le_mul_of_nonneg_left (h i x hx hn) (by positivity : 0 ≤ 2 / ε)
      rw [div_mul_cancel₀ _ hε.ne'] at hb
      unfold r
      linarith
    have hc := (hd i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
    filter_upwards [hc.eventually (gt_mem_nhds hneg)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  let u : OpenLineSection M := {
    coord := fun i x => w i x • t.coord i x
    smooth := by
      intro i x hx
      apply ContDiffAt.contDiffWithinAt
      by_cases hu : x ∈ t.U i
      · exact ((hw i).contDiffAt ((C.chartOpen i).mem_nhds hx)).smul
          ((t.smooth i).contDiffAt ((t.isOpen i).mem_nhds hu))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz i x hx hu] with y hy
      change w i y = 0 at hy
      simp [hy]
    transform := by
      intro a x hx
      have he : w (C.source a) x = w (C.target a) (C.arrow a x) := by
        simp only [w, r, s.size_transform P a x hx]
      rw [← he, mul_smul_comm]
      by_cases hu : x ∈ t.U (C.source a)
      · rw [t.transform a x hx hu]
      have hn : w (C.source a) x = 0 := (hz _ _ (C.overlapSub a hx) hu).eq_of_nhds
      simp only [hn, zero_smul] }
  refine ⟨u, ?_⟩
  intro i x _ hs
  change w i x • t.coord i x = _
  simp only [w, r, s.size_zero P hs, mul_zero, sub_zero, Real.smoothTransition.one, one_smul]

end SectionAlongZeros

end WP.Geometry.Cohomology
