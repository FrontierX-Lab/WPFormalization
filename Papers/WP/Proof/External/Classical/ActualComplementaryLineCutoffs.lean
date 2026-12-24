import Papers.WP.Proof.External.Classical.ActualFlattenedLineConnection

/-! Trivializations with complementary weights separate the two curvatures. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology.LineTrivializationCutoff

variable {I A : Type} {d : ℕ}
    {C : OpenSmoothChartArrows I A (RealChartPoint d)} {L M : OpenComplexLineFrames C}
    (P : LineTrivializationCutoff L)

def boost : LineTrivializationCutoff L := { P with
  weight i x := Real.smoothTransition (3 * P.weight i x)
  regular i := Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.mul (P.regular i))
  supported i x hx h := by
    filter_upwards [P.supported i x hx h] with y hy
    change P.weight i y = 0 at hy
    simp only [hy, mul_zero, Real.smoothTransition.zero, Pi.zero_apply]
  agrees a x hx := by rw [P.agrees a x hx] }

theorem boost_eq_one {i : I} {x : RealChartPoint d} (hx : x ∈ C.chart i)
    (h : 1 < 3 * P.weight i x) : P.boost.weight i =ᶠ[𝓝 x] 1 := by
  have hc : ContinuousAt (fun y => 3 * P.weight i y) x :=
    continuousAt_const.mul ((P.regular i).continuousOn.continuousAt ((C.chartOpen i).mem_nhds hx))
  filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
  exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

theorem separate (Q : LineTrivializationCutoff M)
    (D : OpenComplexLineConnection C L) (E : OpenComplexLineConnection C M)
    (cover : ∀ i x, x ∈ C.chart i → 1 ≤ P.weight i x + Q.weight i x) :
    WP.External.TopPairing.SeparateCurvatures L M := by
  refine ⟨P.boost.flatten D, Q.boost.flatten E, ?_⟩
  intro i x hx
  by_cases hp : 1 < 3 * P.weight i x
  · exact Or.inl (P.boost.curvature_flatten D hx (P.boost_eq_one hx hp))
  · exact Or.inr (Q.boost.curvature_flatten E hx (Q.boost_eq_one hx (by linarith [cover i x hx])))

end WP.Geometry.Cohomology.LineTrivializationCutoff
