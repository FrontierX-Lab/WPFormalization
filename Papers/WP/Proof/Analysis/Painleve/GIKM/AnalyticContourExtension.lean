import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Analytic germs through contour points glue on a dense complement.
Finite junctions are removed by the local slower-than-pole estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis

open Complex Filter Metric Set
open scoped Topology

/-- Local holomorphic extensions that agree with the same function on a dense
set define one holomorphic function on the entire open set of extension. -/
theorem exists_analyticOnNhd_eqOn_of_dense_germs {U D : Set ℂ} (hU : Dense U) (hD : IsOpen D)
    {f : ℂ → ℂ}
    (h : ∀ p ∈ D, ∃ A : ℂ → ℂ, AnalyticAt ℂ A p ∧
      ∀ᶠ z in 𝓝 p, z ∈ U → A z = f z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f (D ∩ U) := by
  classical
  choose A hA hTrace using h
  let F (z : ℂ) := if hz : z ∈ D then A z hz z else f z
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    apply (hA p hp).congr
    have hDom : ∀ᶠ w in 𝓝 p, w ∈ D := hD.mem_nhds hp
    obtain ⟨r, hr, hSmall⟩ := eventually_nhds_iff_ball.mp
      (hDom.and ((hA p hp).eventually_analyticAt.and (hTrace p hp)))
    filter_upwards [ball_mem_nhds p hr] with w hw
    obtain ⟨hwD, hwA, _⟩ := hSmall w hw
    have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU w)
    have hW : A w hwD =ᶠ[𝓝[U] w] A p hp := by
      have hBallNear : ∀ᶠ z in 𝓝 w, z ∈ ball p r := isOpen_ball.mem_nhds hw
      filter_upwards [(hTrace w hwD).filter_mono nhdsWithin_le_nhds,
        hBallNear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hLeft hBall hzU
      exact (hLeft hzU).trans ((hSmall z hBall).2.2 hzU).symm
    have hLeft := (hA w hwD).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := U))
    have hRight := hwA.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := U))
    have hEq : A w hwD w = A p hp w :=
      tendsto_nhds_unique hLeft (hRight.congr' hW.symm)
    simp only [F, dite_eq_left hwD, hEq]
  · intro p hp
    exact (dite_eq_left hp.1).trans ((hTrace p hp.1).self_of_nhds hp.2)

/-- A bound on a dense set near the limiting point passes to all points
where the same function is continuous on an open domain. -/
theorem tendsto_nhdsWithin_of_dense_of_continuousOn {U D : Set ℂ} (hU : Dense U)
    (hUD : U ⊆ D) {f : ℂ → ℂ} (hf : ContinuousOn f D)
    {p L : ℂ} (h : Tendsto f (𝓝[U] p) (𝓝 L)) : Tendsto f (𝓝[D] p) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hSmall⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro z hzD hz
  have hzB : z ∈ ball p δ := mem_ball.mpr hz
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU z)
  have hBd : ∀ᶠ w in 𝓝[U] z, dist (f w) L ≤ ε / 2 := by
    have hBallNear : ∀ᶠ w in 𝓝 z, w ∈ ball p δ := isOpen_ball.mem_nhds hzB
    filter_upwards [hBallNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hwU
    exact (hSmall hwU (mem_ball.mp hw)).le
  have hLim : Tendsto (fun w => dist (f w) L) (𝓝[U] z) (𝓝 (dist (f z) L)) :=
    ((continuous_id.dist continuous_const).tendsto (f z)).comp
      ((hf z hzD).tendsto.mono_left (nhdsWithin_mono z hUD))
  exact (isClosed_Iic.mem_of_tendsto hLim hBd).trans_lt (half_lt_self hε)

/-- A function holomorphic away from finitely many points extends through
all of them when the product with the corresponding local coordinate tends to zero. -/
theorem exists_entire_eqOn_compl_finite_of_mul_tendsto_zero {P : Set ℂ} (hP : P.Finite)
    {f : ℂ → ℂ} (hA : AnalyticOnNhd ℂ f Pᶜ)
    (hO : ∀ p ∈ P, Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ EqOn F f Pᶜ := by
  classical
  let F (z : ℂ) := if z ∈ P then limUnder (𝓝[≠] z) f else f z
  refine ⟨F, ?_, fun z hz => ite_eq_right hz⟩
  intro p
  by_cases hp : p ∈ P
  · let V := (P \ {p})ᶜ
    have hV : IsOpen V := (hP.subset sdiff_subset).isClosed.isOpen_compl
    have hpV : p ∈ V := fun hp' => hp'.2 (mem_singleton p)
    have hDom : V \ {p} ⊆ Pᶜ := by
      intro z hz hzP
      exact hz.1 ⟨hzP, hz.2⟩
    have hF : DifferentiableOn ℂ f (V \ {p}) := (hA.mono hDom).differentiableOn
    have hL : Tendsto (fun z => (z - p) * (f z - f p)) (𝓝[≠] p) (𝓝 0) := by
      have hId : Tendsto (fun z : ℂ => z) (𝓝 p) (𝓝 p) := tendsto_id
      have hX : Tendsto (fun z => (z - p) * f p) (𝓝[≠] p) (𝓝 0) := by
        simpa only [sub_self, zero_mul] using
          ((hId.sub_const p).mul_const (f p)).mono_left nhdsWithin_le_nhds
      simpa only [sub_zero, mul_sub] using (hO p hp).sub hX
    have hLittle : (fun z => f z - f p) =o[𝓝[≠] p] (fun z => (z - p)⁻¹) := by
      apply Asymptotics.isLittleO_of_tendsto'
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact fun h => (inv_ne_zero (sub_ne_zero.mpr hz) h).elim
      · simpa only [div_inv_eq_mul, mul_comm] using hL
    have hExt := (differentiableOn_update_limUnder_of_isLittleO (hV.mem_nhds hpV) hF
      hLittle).differentiableAt (hV.mem_nhds hpV)
    apply hExt.congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hpV] with z hz
    by_cases he : z = p
    · subst z
      simp [F, hp]
    · have hzP : z ∉ P := fun h => hz ⟨h, he⟩
      simp [F, hzP, Function.update_of_ne he]
  · apply (hA p hp).differentiableAt.congr_of_eventuallyEq
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hp] with z hz
    exact ite_eq_right hz

end WP.Analysis
