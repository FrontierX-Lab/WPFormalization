import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereConditionalLimit
import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Geometry.ActualUnitCuspOldWindow
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

/-! The projection displacement term in (Y.13) is supplied by the actual
unit-horocycle projection and the original full conditional area marginal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups ENNReal Topology ProbabilityTheory unitInterval

namespace WP.V5.Brownian

open Set Filter Metric MeasureTheory ProbabilityTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The same framed vertical unit-cusp projection used in (21.1) and (Y.12). -/
def originalSphereUnitCuspProjection (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] : OrbitSurface Γ → OrbitSurface Γ :=
  (Classical.choose_spec (Classical.choose_spec
    (actual_complete_unit_cusp_framed_displacement_tail Γ))).choose

/-- The actual core lies outside the open unit cusp in every genuine
primitive period-one frame of this same surface. -/
theorem original_sphere_unit_cusp_projection_range_subset_outside
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [Fintype (ParabolicCuspClass Γ)]
    (A : SL(2,ℝ)) (a : primitiveParabolics Γ)
    (hA : WP.Geometry.HyperbolicMargulis.inFrame A a.val = unipotent 1 ∨
      WP.Geometry.HyperbolicMargulis.inFrame A a.val = -unipotent 1) :
    range (originalSphereUnitCuspProjection Γ) ⊆
      (OrbitSurface.projection Γ '' ((fun p : ℍ => A • p) '' horoballStrip 1 1))ᶜ := by
  let π := OrbitSurface.projection Γ
  let T := originalSphereUnitCuspProjection Γ
  let h := actual_complete_unit_cusp_framed_displacement_tail Γ
  let g := h.choose
  let P := h.choose_spec.choose
  have hSpec := h.choose_spec.choose_spec.choose_spec
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
  change range T ⊆ (π '' ((fun p : ℍ => A • p) '' horoballStrip 1 1))ᶜ
  have hRange : range T = (⋃ k, π '' ((fun p : ℍ => P k • p) '' horoballStrip 1 1))ᶜ :=
    hSpec.2.2.2.2.2.1
  have hSame : π '' ((fun p : ℍ => A • p) '' horoballStrip 1 1) =
      π '' ((fun p : ℍ => P c • p) '' horoballStrip 1 1) := by
    rw [WP.V5.Spectral.ActualFilledNormal.actual_unit_cusp_region_eq_cut Γ A a hA,
      WP.V5.Spectral.ActualFilledNormal.actual_unit_cusp_region_eq_cut Γ (P c) (g c) (hSpec.2.1 c),
      hSpec.1 c]
  rw [hRange,hSame]
  exact compl_subset_compl.mpr
    (subset_iUnion (fun k => π '' ((fun p : ℍ => P k • p) '' horoballStrip 1 1)) c)

/-- Its normalized original full-area depth tail has the uniform exponential
bound, even before specifying the number of cusp labels. -/
theorem original_sphere_cusp_projection_depth
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    let μ := (OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ
    let T := originalSphereUnitCuspProjection Γ
    Measurable T ∧ ∀ u : ℝ, 0 ≤ u →
      μ {x | u < dist x (T x)} ≤ ENNReal.ofReal (Real.exp (-u)) := by
  obtain ⟨_,_,hT,_,_,_,_,_,hNorm,_⟩ := (Classical.choose_spec (Classical.choose_spec
    (actual_complete_unit_cusp_framed_displacement_tail Γ))).choose_spec
  refine ⟨hT,?_⟩
  intro u hu
  let A := OrbitSurface.area Γ univ
  let m : ℝ≥0∞ := Fintype.card (ParabolicCuspClass Γ)
  let μ := A⁻¹ • OrbitSurface.area Γ
  have hA : A ≠ 0 := (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne'
  let : IsProbabilityMeasure μ := ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hA hArea]⟩
  have hZero := hNorm 0 le_rfl
  simp only [neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] at hZero
  have hCap : m/A ≤ 1 := by
    rw [← hZero,← (measure_univ (μ:=μ))]
    exact measure_mono (subset_univ _)
  change μ {x | u < dist x (originalSphereUnitCuspProjection Γ x)} ≤ _
  calc
    _ = m*ENNReal.ofReal (Real.exp (-u))/A := hNorm u hu
    _ = (m/A)*ENNReal.ofReal (Real.exp (-u)) := by simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul' hCap (le_refl (ENNReal.ofReal (Real.exp (-u))))

/-- The original unit-cusp projection supplies the depth event in the
conditional measured proof of (Y.13), with no expected-distance input.
Both the conditional sampling law and the scaled distance comparison
are required on the actual surface from which the root is sampled. -/
theorem original_sphere_cusp_projection_annealed_tail
    {Ωs Ys Es : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] [∀ n, MeasurableSpace (Ys n)]
    [∀ n, MetricSpace (Es n)] [∀ n, SecondCountableTopology (Es n)]
    [∀ n, MeasurableSpace (Es n)] [∀ n, BorelSpace (Es n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (ρ : ∀ n, Kernel (Ωs n) (I × Ys n)) [∀ n, IsMarkovKernel (ρ n)]
    (Γ : ∀ n, Ωs n → Subgroup SL(2,ℝ))
    [∀ n ω, DiscreteTopology (Γ n ω)] [∀ n ω, IsCancelSMul (Γ n ω) ℍ]
    [∀ n ω, Fintype (ParabolicCuspClass (Γ n ω))]
    (hArea : ∀ n ω, OrbitSurface.area (Γ n ω) univ ≠ ⊤)
    (encode : ∀ n ω, OrbitSurface (Γ n ω) → Ys n)
    (hEncode : ∀ n ω, Measurable (encode n ω))
    (hOriginal : ∀ n ω, (ρ n).snd ω =
      (((OrbitSurface.area (Γ n ω) univ)⁻¹ • OrbitSurface.area (Γ n ω))).map (encode n ω))
    (raw trim : ∀ n, Ωs n × Ys n → Es n)
    (hRaw : ∀ n, Measurable (raw n)) (hTrim : ∀ n, Measurable (trim n))
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hScale : Tendsto L atTop atTop)
    (hDist : ∀ n ω x,
      dist (trim n (ω,encode n ω x)) (raw n (ω,encode n ω x)) =
        dist x (originalSphereUnitCuspProjection (Γ n ω) x)/L n) :
    ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n)
      {w | ε < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}) atTop (𝓝 0) := by
  intro ε hε
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-ε*L n))) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (hScale.const_mul_atTop_of_neg (neg_lt_zero.mpr hε))
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    change Tendsto (fun n => ENNReal.ofReal (Real.exp ((-ε)*L n))) atTop (𝓝 (ENNReal.ofReal 0)) at h
    rw [ENNReal.ofReal_zero] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro n
  let A (ω : Ωs n) := {y : Ys n | ε < dist (trim n (ω,y)) (raw n (ω,y))}
  let E : Set (Ωs n × (I × Ys n)) :=
    {w | ε < dist (trim n (w.1,w.2.2)) (raw n (w.1,w.2.2))}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (((hTrim n).comp (measurable_fst.prodMk measurable_snd.snd)).dist
      ((hRaw n).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hA (ω : Ωs n) : MeasurableSet (A ω) := measurableSet_lt measurable_const
    (((hTrim n).comp (measurable_const.prodMk measurable_id)).dist
      ((hRaw n).comp (measurable_const.prodMk measurable_id)))
  have hProb (ω : Ωs n) : ρ n ω (Prod.mk ω ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-ε*L n)) := by
    change ρ n ω (Prod.snd ⁻¹' A ω) ≤ _
    rw [← Measure.map_apply measurable_snd (hA ω),← Kernel.snd_apply,hOriginal n ω,
      Measure.map_apply (hEncode n ω) (hA ω)]
    have he : (encode n ω) ⁻¹' A ω =
        {x | ε*L n < dist x (originalSphereUnitCuspProjection (Γ n ω) x)} := by
      ext x
      change ε < dist (trim n (ω,encode n ω x)) (raw n (ω,encode n ω x)) ↔ _
      rw [hDist n ω x,lt_div_iff₀ (hL n)]
      rfl
    rw [he]
    simpa only [neg_mul] using (original_sphere_cusp_projection_depth (Γ n ω) (hArea n ω)).2
      (ε*L n) (mul_nonneg hε.le (hL n).le)
  change (P n ⊗ₘ ρ n) E ≤ _
  rw [Measure.compProd_apply hE]
  exact (lintegral_mono hProb).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

end WP.V5.Brownian
