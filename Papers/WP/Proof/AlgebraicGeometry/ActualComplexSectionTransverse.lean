import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionSmallCutoff
import Mathlib.Analysis.Analytic.IsolatedZeros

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


theorem transverse (hU : U ∈ 𝓝 (0 : ℂ)) (hp : ContDiffOn ℝ ∞ p U)
    (hi : p 0 ∈ C.chart i) (ha : AnalyticAt ℂ (s.coord i ∘ p) 0)
    (hz : s.coord i (p 0) = 0) (hd : deriv (s.coord i ∘ p) 0 ≠ 0) :
    ∃ r > 0, closedBall 0 r ⊆ U ∧ MapsTo p (closedBall 0 r) (C.chart i) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (readDisk (w.nearZero s D ε) i p) (ball 0 r) ∧
        (∫ z in ball 0 r, readDisk (w.nearZero s D ε) i p z) = 1 := by
  let f := s.coord i ∘ p
  let v := dslope f 0
  have hv : AnalyticAt ℂ v 0 := by
    obtain ⟨q,hq⟩ := ha
    exact ⟨q.fslope,hq.has_fpower_series_dslope_fslope⟩
  have hn : v 0 ≠ 0 := by rwa [show v 0 = deriv f 0 from dslope_same _ _]
  have hu := (hp.continuousOn.continuousAt hU).preimage_mem_nhds ((C.chartOpen i).mem_nhds hi)
  have ht := (eventually_mem_set.mpr hU).and ((eventually_mem_set.mpr hu).and
    (hv.eventually_analyticAt.and (hv.continuousAt.eventually_ne hn)))
  obtain ⟨r,hr,hm⟩ := nhds_basis_closedBall.mem_iff.mp ht
  have hh : closedBall 0 r ⊆ U := fun _ h => (hm h).1
  have he : MapsTo p (closedBall 0 r) (C.chart i) := fun _ h => (hm h).2.1
  have hs : ContDiffOn ℝ ∞ v (closedBall 0 r) :=
    fun _ h => ((hm h).2.2.1.restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  refine ⟨r,hr,hh,he,w.small_limit s D hr (hp.mono hh) he hs (fun _ h => (hm h).2.2.2) ?_⟩
  intro z _
  have h : f 0 = 0 := hz
  change f z = z * dslope f 0 z
  simpa only [sub_zero,smul_eq_mul,h] using (sub_smul_dslope f 0 z).symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.Weight
