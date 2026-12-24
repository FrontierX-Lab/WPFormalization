import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionUniformBound

/-! Complementary smooth cutoffs on an arbitrary chart set using one invariant metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L M : OpenComplexLineFrames C}


namespace Weight

variable (w : Weight L) (s : OpenLineSection L) (t : SectionAlongZeros s M)
    (ε : ℝ) (he : 0 < ε)
    (hb : ∀ i x, x ∈ C.chart i → x ∉ t.U i → ε ≤ w.squared s i x)

def scaled (i : I) (x : RealModel d) : ℝ := (4 / ε) * w.squared s i x - 1

theorem scaled_smooth (i : I) : ContDiffOn ℝ ∞ (w.scaled s ε i) (C.chart i) :=
  (contDiffOn_const.mul (w.smooth_sq s i)).sub contDiffOn_const

def outside : LineTrivializationCutoff L where
  U i := C.chart i ∩ (s.coord i) ⁻¹' {0}ᶜ
  isOpen i := (s.smooth i).continuousOn.isOpen_inter_preimage (C.chartOpen i)
    isClosed_singleton.isOpen_compl
  scalar i x := (s.coord i x)⁻¹
  smooth i := ((s.smooth i).mono Set.inter_subset_left).inv (fun _ hx => hx.2)
  nonzero _ _ hx := inv_ne_zero hx.2
  transition a x hx _ _ := by
    rw [← s.transform a x hx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (L.nonzero a x hx), one_mul]
  weight i x := Real.smoothTransition (w.scaled s ε i x)
  regular i := Real.smoothTransition.contDiff.comp_contDiffOn (w.scaled_smooth s ε i)
  supported i x hx hn := by
    have hz : s.coord i x = 0 := by
      by_contra hne
      exact hn ⟨hx,hne⟩
    have hneg : w.scaled s ε i x < 0 := by simp [scaled,squared,hz]
    have hc := (w.scaled_smooth s ε i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
    filter_upwards [hc.eventually (gt_mem_nhds hneg)] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  agrees a x hx := by simp only [scaled,w.invariant s a x hx]

def inside : LineTrivializationCutoff M where
  U := t.U
  isOpen := t.isOpen
  scalar i x := (t.coord i x)⁻¹
  smooth i := (t.smooth i).inv (t.live i)
  nonzero i x hx := inv_ne_zero (t.live i x hx)
  transition a x hx hu _ := by
    rw [← t.transform a x hx hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ (M.nonzero a x hx),
      one_mul]
  weight i x := 1 - Real.smoothTransition (w.scaled s ε i x)
  regular i := contDiffOn_const.sub
    (Real.smoothTransition.contDiff.comp_contDiffOn (w.scaled_smooth s ε i))
  supported i x hx hn := by
    have hpos : 1 < w.scaled s ε i x := by
      have h := mul_le_mul_of_nonneg_left (hb i x hx hn) (by positivity : 0 ≤ 4 / ε)
      rw [div_mul_cancel₀ _ he.ne'] at h
      unfold scaled
      linarith
    have hc := (w.scaled_smooth s ε i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
    filter_upwards [hc.eventually (lt_mem_nhds hpos)] with y hy
    exact sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le (le_of_lt hy)).symm
  agrees a x hx := by simp only [scaled,w.invariant s a x hx]

end Weight

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
