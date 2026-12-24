import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalGreenCompactMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventIdentities
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent

/-! Uniform positive energy bounds pass from signed differences to the
actual negative resolvent on the varying complete surfaces. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane InnerProductSpace NNReal Topology
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

private theorem normal_compact_green_test_norm {p : ℝ≥0} {K : Set ℍ} {f : ℍ → ℂ}
    (hK : IsCompact K) (hInj : InjOn (OrbitSurface.projection (sourceGroup p)) K)
    (u : NormalCompactGreenTest p K f) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    ‖u.memLp.toLp u.value‖ = (eLpNorm f 2 (volume.restrict K)).toReal := by
  dsimp only
  let Γ := sourceGroup p
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete p
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free p
  let π := OrbitSurface.projection Γ
  let μ := ActualPDE.surfaceArea Γ
  have hπ := OrbitSurface.continuous_projection Γ
  have hQ : MeasurableSet (π '' K) := (hK.image hπ).measurableSet
  have hPres := OrbitSurface.measurePreserving_projection_area_restrict Γ hK.measurableSet hInj
  have hInd : (π '' K).indicator u.value =ᵐ[μ] u.value := ae_of_all _ (fun x => by
    by_cases hx : x ∈ π '' K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,u.zero_off_chart x hx])
  have hVal : f =ᵐ[volume.restrict K] u.value ∘ π := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (u.readout x hx).symm
  rw [Lp.norm_toLp,← eLpNorm_congr_ae hInd,eLpNorm_indicator_eq_eLpNorm_restrict hQ,
    eLpNorm_congr_ae hVal,
    eLpNorm_comp_measurePreserving u.continuous_value.aestronglyMeasurable hPres]

/-- The original fixed profiles have their physical local Hilbert inner
product on every quotient using the same injective chart. -/
theorem normal_compact_green_test_inner {p : ℝ≥0} {K : Set ℍ} {f g : ℍ → ℂ}
    (hK : IsCompact K) (hInj : InjOn (OrbitSurface.projection (sourceGroup p)) K)
    (u : NormalCompactGreenTest p K f) (v : NormalCompactGreenTest p K g) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    inner ℂ (v.memLp.toLp v.value) (u.memLp.toLp u.value) =
      ∫ x in K, inner ℂ (g x) (f x) := by
  dsimp only
  let Γ := sourceGroup p
  let : DiscreteTopology Γ := literalNormalSourceFamily.discrete p
  let : IsCancelSMul Γ ℍ := literalNormalSourceFamily.free p
  let π := OrbitSurface.projection Γ
  let μ := ActualPDE.surfaceArea Γ
  let F (q : ActualPDE.Surface Γ) := inner ℂ (v.value q) (u.value q)
  have hπ := OrbitSurface.continuous_projection Γ
  have hQ : MeasurableSet (π '' K) := (hK.image hπ).measurableSet
  have hF : Continuous F := v.continuous_value.inner u.continuous_value
  have hPres := OrbitSurface.measurePreserving_projection_area_restrict Γ hK.measurableSet hInj
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ q, F q ∂μ := by
      apply integral_congr_ae
      filter_upwards [v.memLp.coeFn_toLp,u.memLp.coeFn_toLp] with q hv hu
      exact congrArg₂ (inner ℂ) hv hu
    _ = ∫ q in π '' K, F q ∂μ := by
      rw [← integral_indicator hQ]
      apply integral_congr_ae
      exact ae_of_all _ (fun q => by
        by_cases hq : q ∈ π '' K
        · rw [indicator_of_mem hq]
        · rw [indicator_of_notMem hq,show F q = 0 by simp [F,u.zero_off_chart q hq]])
    _ = ∫ x in K, F (π x) := by
      rw [← hPres.map_eq]
      exact integral_map hPres.measurable.aemeasurable hF.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact congrArg₂ (inner ℂ) (v.readout x hx) (u.readout x hx)

/-- The spherical Green operator is the exact original graph negative
resolvent on the normalized family. -/
theorem literal_source_spherical_green_eq_partialResolvent (p : ℝ≥0)
    (s : ℝ) (hs : 1 < s) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    literalSourceSphericalGreen p s hs =
      partialResolvent
        (ActualOperator.laplacian (sourceGroup p) (literalNormalSourceFamily.graph p))
        (-((s * (s - 1) : ℝ) : ℂ)) := by
  dsimp only
  let Γ := literalSourceSurfaceGroup p
  let l := literalSourceSurfaceSL2Lift p
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete p
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free p
  let hG := literalNormalSourceFamily.graph p
  let A := ActualOperator.laplacian l.group hG
  let R := originalGreenSphericalOperator Γ l s hs
  have hI := original_green_spherical_operator_actual_resolvent Γ l s hs hG
  have hR : IsResolventAt A (-((s * (s - 1) : ℝ) : ℂ)) := by
    refine ⟨R,?_,?_⟩
    · intro y
      obtain ⟨h,hy⟩ := hI.1 y
      exact ⟨h,by simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
        neg_smul,sub_neg_eq_add] using hy⟩
    · intro x
      simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,neg_smul,
        sub_neg_eq_add] using hI.2 x
  change R = partialResolvent A _
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨h,hy⟩ := hI.1 y
  have he : A ⟨R y,h⟩ - (-((s * (s - 1) : ℝ) : ℂ)) • R y = y := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,neg_smul,
      sub_neg_eq_add] using hy
  have hx := partialResolvent_left A _ hR ⟨R y,h⟩
  rw [he] at hx
  exact hx.symm

private theorem literal_source_spherical_green_apply_bound (p : ℝ≥0) (s : ℝ)
    (hs : 1 < s) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    ∀ u : ActualPDE.L2Space (sourceGroup p),
      ‖literalSourceSphericalGreen p s hs u‖ ≤ ‖u‖ / (s * (s - 1)) := by
  dsimp only
  let Γ := literalSourceSurfaceGroup p
  let l := literalSourceSurfaceSL2Lift p
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete p
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free p
  let hG := literalNormalSourceFamily.graph p
  let A := ActualOperator.laplacian l.group hG
  let R := originalGreenSphericalOperator Γ l s hs
  have hI := original_green_spherical_operator_actual_resolvent Γ l s hs hG
  have hNeg := neg_lt_zero.mpr (mul_pos (zero_lt_one.trans hs) (sub_pos.mpr hs))
  intro u
  change ‖R u‖ ≤ _
  rw [← neg_neg (s * (s - 1))]
  apply negative_resolvent_apply_bound A (ActualOperator.laplacian_nonnegative l.group hG)
    _ hNeg R
  intro y
  obtain ⟨h,hy⟩ := hI.1 y
  exact ⟨h,by simpa only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_one,neg_smul,sub_neg_eq_add] using hy⟩

/-- The separate negative-resolvent compact coefficient is continuous
under the same literal chart transport, via a uniform large shift. -/
theorem continuous_actual_normal_negative_green_compact_matrix
    (T : Set ℝ≥0) (s : ℝ) (hs : 1 < s)
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L)
    (u₀ v₀ : ℍ → ℂ) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hInjK : ∀ p : T, InjOn (OrbitSurface.projection (sourceGroup p)) K)
    (hInjL : ∀ p : T, InjOn (OrbitSurface.projection (sourceGroup p)) L)
    (u : (p : T) → NormalCompactGreenTest p L u₀)
    (v : (p : T) → NormalCompactGreenTest p K v₀) :
    Continuous (fun p : T =>
      let _ := literalNormalSourceFamily.discrete (p : ℝ≥0)
      let _ := literalNormalSourceFamily.free (p : ℝ≥0)
      inner ℂ ((v p).memLp.toLp (v p).value)
        (literalSourceSphericalGreen p s hs ((u p).memLp.toLp (u p).value))) := by
  let w (n : ℕ) := (n : ℝ) + 2
  have hw (n : ℕ) : 1 < w n := by
    dsimp only [w]
    linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let F (p : T) :=
    let _ := literalNormalSourceFamily.discrete (p : ℝ≥0)
    let _ := literalNormalSourceFamily.free (p : ℝ≥0)
    inner ℂ ((v p).memLp.toLp (v p).value)
      (literalSourceSphericalGreen p s hs ((u p).memLp.toLp (u p).value))
  let G (n : ℕ) (p : T) :=
    let _ := literalNormalSourceFamily.discrete (p : ℝ≥0)
    let _ := literalNormalSourceFamily.free (p : ℝ≥0)
    inner ℂ ((v p).memLp.toLp (v p).value)
      (literalSourceSphericalGreen p s hs ((u p).memLp.toLp (u p).value) -
        literalSourceSphericalGreen p (w n) (hw n) ((u p).memLp.toLp (u p).value))
  let C := (eLpNorm v₀ 2 (volume.restrict K)).toReal *
    (eLpNorm u₀ 2 (volume.restrict L)).toReal
  have hConv : TendstoUniformly G F atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hFar : Tendsto w atTop atTop :=
      tendsto_atTop_add_const_right (atTop : Filter ℕ) (2 : ℝ) tendsto_natCast_atTop_atTop
    have hLim : Tendsto (fun n => C / w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hFar
    filter_upwards [hLim.eventually (Iio_mem_nhds hε)] with n hn
    intro p
    let : DiscreteTopology (sourceGroup p) := literalNormalSourceFamily.discrete p
    let : IsCancelSMul (sourceGroup p) ℍ := literalNormalSourceFamily.free p
    let u₁ := (u p).memLp.toLp (u p).value
    let v₁ := (v p).memLp.toLp (v p).value
    have hDen : w n ≤ w n * (w n - 1) := by
      have h₂ : 2 ≤ w n := by
        dsimp only [w]
        linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h0 : 0 ≤ w n := (zero_lt_one.trans (hw n)).le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (by linarith : 1 ≤ w n - 1) h0
    rw [dist_eq_norm]
    change ‖inner ℂ v₁ (literalSourceSphericalGreen p s hs u₁) -
      inner ℂ v₁ (literalSourceSphericalGreen p s hs u₁ -
        literalSourceSphericalGreen p (w n) (hw n) u₁)‖ < ε
    rw [inner_sub_right,sub_sub_cancel]
    calc
      _ ≤ ‖v₁‖ * ‖literalSourceSphericalGreen p (w n) (hw n) u₁‖ := norm_inner_le_norm _ _
      _ ≤ ‖v₁‖ * (‖u₁‖ / (w n * (w n - 1))) :=
        mul_le_mul_of_nonneg_left (literal_source_spherical_green_apply_bound p _ (hw n) u₁)
          (norm_nonneg _)
      _ ≤ C / w n := by
        rw [← mul_div_assoc,show ‖v₁‖ = _ from normal_compact_green_test_norm hK (hInjK p) (v p),
          show ‖u₁‖ = _ from normal_compact_green_test_norm hL (hInjL p) (u p)]
        exact div_le_div_of_nonneg_left (by positivity)
          (zero_lt_one.trans (hw n)) hDen
      _ < ε := hn
  exact hConv.continuous (Frequently.of_forall fun n =>
    continuous_actual_normal_signed_green_compact_matrix T s (w n) hs (hw n)
      K L hK hL u₀ v₀ hu₀ hv₀ hInjK hInjL u v)

end WP.V5.Spectral.SchulzeExact
