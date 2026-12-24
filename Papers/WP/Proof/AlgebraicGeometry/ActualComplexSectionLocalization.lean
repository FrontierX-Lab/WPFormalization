import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCollisionVanishing

/-! Localize a curvature representative at the zero locus of a genuine line section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight

open WP.External.TopPairing

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L : OpenComplexLineFrames C}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection C L)
    {ε : ℝ} (he : 0 < ε)

def nearZero (ε : ℝ) : OpenComplexLineConnection C L :=
  (w.outside s ε).flatten D

theorem nearZero_class (ε : ℝ) :
    (w.nearZero s D ε).inEvenRing = D.inEvenRing :=
  congrArg (DirectSum.of _ 1) ((w.nearZero s D ε).firstChernQuotient_eq D)

include he in
theorem nearZero_curvature {i : I} {x : RealModel d} (hx : x ∈ C.chart i)
    (hl : ε / 2 < w.squared s i x) :
    (w.nearZero s D ε).curvature.val i x = 0 := by
  have h : 1 < w.scaled s ε i x := by
    unfold scaled
    rw [div_mul_eq_mul_div,lt_sub_iff_add_lt,lt_div_iff₀ he]
    linarith
  have hc := (w.scaled_smooth s ε i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
  apply (w.outside s ε).curvature_flatten D hx
  filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
  exact Real.smoothTransition.one_of_one_le hy.le

theorem eventually_outside {i : I} {x : RealModel d} (hx : x ∈ C.chart i)
    (hs : s.coord i x ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (w.nearZero s D ε).curvature.val i x = 0 := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (w.positive_sq s hx hs))] with ε he h
  exact w.nearZero_curvature s D he hx ((half_lt_self (show 0 < ε from he)).trans h)

theorem local_normal {i : I} {x : RealModel d} (hx : x ∈ C.chart i)
    (hz : s.coord i x = 0) (ε : ℝ) :
    (w.nearZero s D ε).localForm i =ᶠ[𝓝 x] D.localForm i := by
  have ht := (w.outside s ε).supported i x hx (fun h => h.2 hz)
  filter_upwards [ht] with y hy
  simp only [nearZero, LineTrivializationCutoff.flatten, hy, Pi.zero_apply, sub_zero,
    one_smul, zero_smul, add_zero]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
