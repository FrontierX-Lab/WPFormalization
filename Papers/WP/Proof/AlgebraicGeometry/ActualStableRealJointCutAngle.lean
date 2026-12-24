import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionLocalization

/-! The angular form on the complement of the divisor, with its normalized curvature. -/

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
    {i : I} {x : RealModel d} {ε : ℝ}

def angle (i : I) (x : RealModel d) :=
  realChernCoefficient.compContinuousAlternatingMap
    (complexLineGaugeForm (fun y => (s.coord i y)⁻¹) x - D.localForm i x)

theorem angle_zero (he : 0 < ε) (hl : ε / 2 < w.squared s i x) :
    angle s (w.nearZero s D ε) i x = 0 := by
  have h : 1 < w.scaled s ε i x := by
    unfold scaled
    rw [div_mul_eq_mul_div, lt_sub_iff_add_lt, lt_div_iff₀ he]
    linarith
  have ho : (w.outside s ε).weight i x = 1 := Real.smoothTransition.one_of_one_le h.le
  simp only [angle, nearZero, LineTrivializationCutoff.flatten, ho, sub_self, zero_smul,
    one_smul, zero_add]
  change realChernCoefficient.compContinuousAlternatingMap
    (complexLineGaugeForm (fun y => (s.coord i y)⁻¹) x -
      complexLineGaugeForm (fun y => (s.coord i y)⁻¹) x) = _
  rw [sub_self]
  exact map_zero (ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ (RealModel d) ℂ ℝ (Fin 1) realChernCoefficient)

theorem angle_germ (hx : x ∈ C.chart i) (he : 0 < ε) (hl : ε / 2 < w.squared s i x) :
    angle s D i =ᶠ[𝓝 x] ((w.nearZero s D ε).differenceForm D).val i := by
  have h : 1 < w.scaled s ε i x := by
    unfold scaled
    rw [div_mul_eq_mul_div, lt_sub_iff_add_lt, lt_div_iff₀ he]
    linarith
  have hc := (w.scaled_smooth s ε i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx)
  filter_upwards [hc.eventually (lt_mem_nhds h), (C.chartOpen i).mem_nhds hx] with y hy hm
  have ho : (w.outside s ε).weight i y = 1 := Real.smoothTransition.one_of_one_le hy.le
  simp only [OpenComplexLineConnection.differenceForm, Set.indicator_of_mem hm, nearZero,
    LineTrivializationCutoff.flatten, ho, sub_self, zero_smul, one_smul, zero_add]
  rfl

include w in
theorem angle_smooth (hx : x ∈ C.chart i) (hs : s.coord i x ≠ 0) :
    ContDiffAt ℝ ∞ (angle s D i) x := by
  have hp := w.positive_sq s hx hs
  have he := w.angle_germ s D hx hp (half_lt_self hp)
  exact (((((w.nearZero s D _).differenceForm D).property.1 i).contDiffAt
    ((C.chartOpen i).mem_nhds hx))).congr_of_eventuallyEq he

include w in
theorem angle_deriv (hx : x ∈ C.chart i) (hs : s.coord i x ≠ 0) :
    extDeriv (angle s D i) x = -D.curvature.val i x := by
  have hp := w.positive_sq s hx hs
  have he := w.angle_germ s D hx hp (half_lt_self hp)
  rw [he.extDeriv_eq, ← C.differential_apply _ i hx,
    OpenComplexLineConnection.differential_differenceForm]
  change (w.nearZero s D _).curvature.val i x - D.curvature.val i x = _
  rw [w.nearZero_curvature s D hp hx (half_lt_self hp), zero_sub]

include w in
theorem angle_overlap (a : A) (hx : x ∈ C.overlap a) (hs : s.coord (C.source a) x ≠ 0) :
    angle s D (C.source a) x = (angle s D (C.target a) (C.arrow a x)).compContinuousLinearMap
      (fderiv ℝ (C.arrow a) x) := by
  have hp := w.positive_sq s (C.overlapSub a hx) hs
  have ht := half_lt_self hp
  have ht' := ht.trans_eq (w.invariant s a x hx)
  rw [(w.angle_germ s D (C.overlapSub a hx) hp ht).eq_of_nhds,
    (w.angle_germ s D (C.mapsTo a hx) hp ht').eq_of_nhds]
  exact ((w.nearZero s D _).differenceForm D).property.2.2 a x hx

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
