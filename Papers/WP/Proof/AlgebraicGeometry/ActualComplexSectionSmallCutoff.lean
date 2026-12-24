import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionDiskRadius

/-! Evaluate the localized curvature on a transverse fibre disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight

open WP.External.TopPairing MeasureTheory Metric Set Pieces.Moving.Radial

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L : OpenComplexLineFrames C}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection C L)
    {ε : ℝ} (he : 0 < ε)

variable {i : I} {U : Set ℂ} {p : ℂ → RealModel d} {u : ℂ → ℂ}


theorem small_limit {r : ℝ} (hr : 0 < r)
    (hp : ContDiffOn ℝ ∞ p (closedBall 0 r))
    (hi : MapsTo p (closedBall 0 r) (C.chart i))
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 r)) (hn : ∀ z ∈ closedBall 0 r, u z ≠ 0)
    (h : ∀ z ∈ closedBall 0 r, s.coord i (p z) = z * u z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (readDisk (w.nearZero s D ε) i p) (ball 0 r) ∧
      (∫ z in ball 0 r, readDisk (w.nearZero s D ε) i p z) = 1 := by
  let K := closedBall (0 : ℂ) r \ ball 0 (r / 2)
  have hc : IsCompact K := (isCompact_closedBall (0 : ℂ) r).diff isOpen_ball
  have hb : K.Nonempty := by
    refine ⟨(r : ℂ),?_⟩
    simp [K,Real.norm_eq_abs,abs_of_pos hr,(half_lt_self hr).le]
  have hf := (w.smooth_sq s i).continuousOn.comp hp.continuousOn hi
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hb (hf.mono sdiff_subset)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hz.2 (mem_ball_self (half_pos hr))
  have ht := w.positive_sq s (hi hz.1)
    ((h z hz.1).symm ▸ mul_ne_zero hz0 (hn z hz.1))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ht)] with ε he hε
  refine w.simple_zero s D he (half_pos hr) isOpen_ball
    (closedBall_subset_ball (half_lt_self hr)) (hp.mono ball_subset_closedBall)
    (hi.mono_left ball_subset_closedBall) (hu.mono ball_subset_closedBall)
    (fun y hy => hn y (ball_subset_closedBall hy))
    (fun y hy => h y (ball_subset_closedBall hy)) ?_
  intro y hy hh
  have hy' : y ∈ K := ⟨ball_subset_closedBall hy,by
    rw [mem_ball,dist_zero_right]
    exact hh.not_gt⟩
  exact ((half_lt_self (show 0 < ε from he)).trans hε).trans_le (hm hy')

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
