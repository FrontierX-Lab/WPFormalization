import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneDegree

/-! Compute the degree on a curve by isolating the single zero of a section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


open WP.Geometry.Cohomology WP.External.TopPairing
variable {I A : Type} {d : ℕ} {C : Cover ι}
    {S : OpenSmoothChartArrows I A (RealModel d)}


namespace Parametrization

variable (P : Parametrization C S)


open Collision Collision.Weight
variable {L : OpenComplexLineFrames S}
    (w : Weight L) (s : OpenLineSection L) (D : OpenComplexLineConnection S L)

def reading (ε : ℝ) (i : ι) :=
  readDisk (w.nearZero s D ε) (P.index i) (P.param i)


theorem away (i : ι) {K : Set ℂ} (hc : IsCompact K)
    (hn : ∀ z ∈ K, s.coord (P.index i) (P.param i z) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, P.reading w s D ε i z = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp
  let f := w.squared s (P.index i) ∘ P.param i
  have hf : ContinuousOn f K := (w.smooth_sq s _).continuousOn.comp
    (P.smooth i).continuous.continuousOn (fun z _ => P.lands i z)
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn h hf
  have ht : 0 < f z := w.positive_sq s (P.lands i z) (hn z hz)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)] with ε he hε
  intro y hy
  have hl : ε / 2 < f y := ((half_lt_self (show 0 < ε from he)).trans hε).trans_le (hm hy)
  unfold reading readDisk
  rw [w.nearZero_curvature s D he (P.lands i y) hl]
  rfl

theorem excise (i : ι) {U : Set ℂ} (ho : IsOpen U)
    (hu : ∀ z ∈ U, C.weight i i z = 1)
    (hn : ∀ z ∈ tsupport (C.weight i i), s.coord (P.index i) (P.param i z) = 0 → z ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z, C.weight i i z * P.reading w s D ε i z) =
      ∫ z in U, P.reading w s D ε i z := by
  filter_upwards [P.away w s D i ((C.compact i).diff ho)
    (fun z hz hs => hz.2 (hn z hz.1 hs))] with ε he
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ U
  · simp only [hu z hz,one_mul,indicator_of_mem hz]
  rw [indicator_of_notMem hz]
  by_cases h : z ∈ tsupport (C.weight i i)
  · exact mul_eq_zero_of_right _ (he z ⟨h,hz⟩)
  have hz' : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
  simp [hz']

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
