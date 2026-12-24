import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionChernNumber

/-! A local Chern calculation on open subsets of a complex fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


theorem open_integral {R : ℝ} (hR : 0 < R) {U : Set ℂ} (ho : IsOpen U)
    (hu : closedBall 0 R ⊆ U) {a : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (hb : ∀ z ∈ U, R < ‖z‖ → a z = complexLineGaugeForm (fun w : ℂ => w⁻¹) z) :
    IntegrableOn (fun z => realLineChernForm a z ![1,Complex.I]) U ∧
      (∫ z in U, realLineChernForm a z ![1,Complex.I]) = 1 := by
  classical
  let g (z : ℂ) := z⁻¹
  let b := U.piecewise a (complexLineGaugeForm g)
  have he {z} (hz : z ∈ U) : b =ᶠ[𝓝 z] a :=
    (ho.eventually_mem hz).mono fun _ h => Set.piecewise_eq_of_mem _ _ _ h
  have h' (z) (hz : R < ‖z‖) : b z = complexLineGaugeForm g z := by
    by_cases h : z ∈ U
    · exact (he h).eq_of_nhds.trans (hb _ h hz)
    exact Set.piecewise_eq_of_notMem _ _ _ h
  have hi {z} (hz : z ∉ U) : b =ᶠ[𝓝 z] complexLineGaugeForm g ∧
      ContDiffAt ℝ ∞ g z ∧ g z ≠ 0 := by
    have hn : R < ‖z‖ := by
      by_contra! hn
      exact hz (hu (by rwa [mem_closedBall,dist_zero_right]))
    have h₀ : z ≠ 0 := norm_pos_iff.mp (hR.trans hn)
    refine ⟨(continuous_norm.continuousAt.eventually (lt_mem_nhds hn)).mono h',?_,inv_ne_zero h₀⟩
    exact ((analyticAt_inv (𝕜 := ℂ) h₀).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hsm : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ U
    · exact (ha.contDiffAt (ho.mem_nhds h)).congr_of_eventuallyEq (he h)
    exact (contDiffAt_complexLineGaugeForm (hi h).2.1 (hi h).2.2).congr_of_eventuallyEq (hi h).1
  obtain ⟨hj,hv⟩ := chern_one hR hsm h'
  have hw : U.indicator (fun z => realLineChernForm a z ![1,Complex.I]) =
      fun z => realLineChernForm b z ![1,Complex.I] := by
    funext z
    by_cases h : z ∈ U
    · rw [indicator_of_mem h,realLineChernForm,realLineChernForm,(he h).extDeriv_eq]
    rw [indicator_of_notMem h,realLineChernForm,(hi h).1.extDeriv_eq,
      extDeriv_complexLineGaugeForm_eq_zero _ ((hi h).2.1.of_le (by simp)) (hi h).2.2]
    exact (map_zero realChernCoefficient).symm
  rw [← integrable_indicator_iff ho.measurableSet,← integral_indicator ho.measurableSet,hw]
  exact ⟨hj,hv⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
