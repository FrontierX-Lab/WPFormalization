import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.NativePrimitiveCount.BallPacking

/-! Integral comparison for one lifted compact ball in the original quotient. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
private theorem uniform_card_deck_smul_mem_closedBall (o : ℍ) (R : ℝ) :
    ∀ z : ℍ, ∃ s : Finset Γ,
      s.card ≤ Nat.card {γ : Γ // dist o ((γ : SL(2, ℝ)) • o) ≤ 2 * R} ∧
      ∀ γ : Γ, γ • z ∈ closedBall o R → γ ∈ s := by
  classical
  let B : Set Γ := {γ : Γ | dist o ((γ : SL(2, ℝ)) • o) ≤ 2 * R}
  have hB : B.Finite := finite_bounded_deck_displacement Γ o (2 * R)
  let F := hB.toFinset
  have hCard : F.card = Nat.card {γ : Γ // dist o ((γ : SL(2, ℝ)) • o) ≤ 2 * R} := by
    exact (Set.ncard_eq_toFinset_card B hB).symm
  intro z
  by_cases h : ∃ γ₀ : Γ, γ₀ • z ∈ closedBall o R
  · obtain ⟨γ₀, hγ₀⟩ := h
    let e := Equiv.mulRight γ₀
    refine ⟨F.map e.toEmbedding, by rw [Finset.card_map,hCard], ?_⟩
    intro γ hγ
    let δ := γ * γ₀⁻¹
    have hδ : δ • (γ₀ • z) = γ • z := by
      rw [← mul_smul]
      change (γ * γ₀⁻¹ * γ₀) • z = γ • z
      rw [inv_mul_cancel_right]
    have hIso : dist (δ • o) (δ • (γ₀ • z)) = dist o (γ₀ • z) :=
      (isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _
    have h1 : dist o (γ • z) ≤ R := by simpa only [dist_comm] using mem_closedBall.mp hγ
    have h0 : dist o (γ₀ • z) ≤ R := by simpa only [dist_comm] using mem_closedBall.mp hγ₀
    have hδF : δ ∈ F := by
      apply (finite_bounded_deck_displacement Γ o (2 * R)).mem_toFinset.mpr
      change dist o (δ • o) ≤ 2 * R
      calc
        _ ≤ dist o (γ • z) + dist (γ • z) (δ • o) := dist_triangle _ _ _
        _ = dist o (γ • z) + dist o (γ₀ • z) := by
          rw [← hδ, dist_comm (δ • (γ₀ • z)), hIso, hδ]
        _ ≤ _ := by linarith only [h1, h0]
    apply Finset.mem_map.mpr
    exact ⟨δ, hδF, inv_mul_cancel_right γ γ₀⟩
  · exact ⟨∅, by simp, fun γ hγ ↦ (h ⟨γ, hγ⟩).elim⟩

omit [IsCancelSMul Γ ℍ] in
/-- The number of translates of a fixed point in a fixed compact ball has
a uniform bound, measured by the movers of the ball center. -/
theorem exists_uniform_card_deck_smul_mem_closedBall (o : ℍ) (R : ℝ) :
    ∃ N : ℕ, ∀ z : ℍ, ∃ s : Finset Γ, s.card ≤ N ∧
      ∀ γ : Γ, γ • z ∈ closedBall o R → γ ∈ s :=
  ⟨_,uniform_card_deck_smul_mem_closedBall Γ o R⟩

private theorem lintegral_lift_closedBall_eq (o : ℍ) (R : ℝ)
    {f : OrbitSurface Γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in closedBall o R, f (OrbitSurface.projection Γ z)) =
      ∫⁻ z in OrbitSurface.fundamentalDomain Γ,
        ∑' γ : Γ, (closedBall o R).indicator (f ∘ OrbitSurface.projection Γ) (γ • z) := by
  rw [← lintegral_indicator isClosed_closedBall.measurableSet,
    (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'']
  have hm (γ : Γ) : Measurable (fun z : ℍ ↦
      (closedBall o R).indicator (f ∘ OrbitSurface.projection Γ) (γ • z)) :=
    ((hf.comp (OrbitSurface.measurable_projection Γ)).indicator
      isClosed_closedBall.measurableSet).comp (measurable_const_smul γ)
  symm
  exact lintegral_tsum (fun γ ↦ (hm γ).aemeasurable)

/-- The original quotient-ball mass is bounded by integrating the same
function over one original upstairs ball. Every projected point in the
closed quotient ball has an upstairs representative in the closed ball. -/
theorem lintegral_quotient_closedBall_le_lift (o : ℍ) (R : ℝ)
    {f : OrbitSurface Γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in closedBall (OrbitSurface.projection Γ o) R, f p ∂OrbitSurface.area Γ) ≤
      ∫⁻ z in closedBall o R, f (OrbitSurface.projection Γ z) := by
  let D := OrbitSurface.fundamentalDomain Γ
  let π := OrbitSurface.projection Γ
  let B := closedBall (π o) R
  rw [lintegral_lift_closedBall_eq Γ o R hf,
    ← lintegral_indicator isClosed_closedBall.measurableSet,
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)]
  rw [lintegral_map (hf.indicator isClosed_closedBall.measurableSet)
    (OrbitSurface.measurable_projection Γ)]
  apply lintegral_mono
  intro z
  change B.indicator f (π z) ≤ ∑' γ : Γ, (closedBall o R).indicator (f ∘ π) (γ • z)
  by_cases hz : π z ∈ B
  · rw [indicator_of_mem hz]
    have hImg : π z ∈ π '' closedBall o R := by
      simpa only [π, OrbitSurface.image_closedBall_projection] using hz
    obtain ⟨y, hy, hyz⟩ := hImg
    obtain ⟨γ, he⟩ := (OrbitSurface.projection_eq_iff Γ z y).mp hyz.symm
    refine le_trans ?_ (ENNReal.le_tsum γ)
    rw [indicator_of_mem (he.symm ▸ hy), Function.comp_apply, he, hyz]
  · rw [indicator_of_notMem hz]
    exact zero_le

private theorem lintegral_lift_closedBall_le_quotient (o : ℍ) (R : ℝ) (N : ℕ)
    (hN : ∀ z : ℍ, ∃ s : Finset Γ, s.card ≤ N ∧
      ∀ γ : Γ, γ • z ∈ closedBall o R → γ ∈ s) :
    ∀ f : OrbitSurface Γ → ℝ≥0∞, Measurable f →
      (∫⁻ z in closedBall o R, f (OrbitSurface.projection Γ z)) ≤
        (N : ℝ≥0∞) * ∫⁻ p, f p ∂OrbitSurface.area Γ := by
  intro f hf
  rw [lintegral_lift_closedBall_eq Γ o R hf,
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ),
    lintegral_map hf (OrbitSurface.measurable_projection Γ)]
  have hMul := lintegral_const_mul (μ := volume.restrict (OrbitSurface.fundamentalDomain Γ))
    (N : ℝ≥0∞) (hf.comp (OrbitSurface.measurable_projection Γ))
  change (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
      ∑' γ : Γ, (closedBall o R).indicator (f ∘ OrbitSurface.projection Γ) (γ • z)) ≤
    (N : ℝ≥0∞) * ∫⁻ z in OrbitSurface.fundamentalDomain Γ, (f ∘ OrbitSurface.projection Γ) z
  rw [← hMul]
  apply lintegral_mono
  intro z
  let π := OrbitSurface.projection Γ
  let F : Γ → ℝ≥0∞ := fun γ ↦ (closedBall o R).indicator (f ∘ π) (γ • z)
  obtain ⟨s, hs, hSub⟩ := hN z
  change ∑' γ, F γ ≤ (N : ℝ≥0∞) * f (π z)
  rw [tsum_eq_sum (s := s) (fun γ hγ ↦ indicator_of_notMem (fun h ↦ hγ (hSub γ h)) _)]
  calc
    _ ≤ ∑ _γ ∈ s, f (π z) := by
      apply Finset.sum_le_sum
      intro γ _
      change F γ ≤ f (π z)
      by_cases hγ : γ • z ∈ closedBall o R
      · rw [show F γ = f (π (γ • z)) from indicator_of_mem hγ _]
        have he : π (γ • z) = π z := (OrbitSurface.projection_eq_iff Γ _ _).mpr
          ⟨γ⁻¹, inv_smul_smul γ z⟩
        rw [he]
      · rw [show F γ = 0 from indicator_of_notMem hγ _]
        exact zero_le
    _ = (s.card : ℝ≥0∞) * f (π z) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (Nat.cast_le.mpr hs) le_rfl

/-- The original upstairs ball mass has a uniform upper bound by the
entire original quotient mass, using only its actual discrete deck action. -/
theorem exists_lintegral_lift_closedBall_le_quotient (o : ℍ) (R : ℝ) :
    ∃ N : ℕ, ∀ f : OrbitSurface Γ → ℝ≥0∞, Measurable f →
      (∫⁻ z in closedBall o R, f (OrbitSurface.projection Γ z)) ≤
        (N : ℝ≥0∞) * ∫⁻ p, f p ∂OrbitSurface.area Γ := by
  obtain ⟨N,hN⟩ := exists_uniform_card_deck_smul_mem_closedBall Γ o R
  exact ⟨N,lintegral_lift_closedBall_le_quotient Γ o R N hN⟩

/-- The folding multiplicity of the original upstairs ball grows at most
exponentially in twice its actual hyperbolic radius. -/
theorem lintegral_lift_closedBall_le_exponential (o : ℍ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℝ), 0 ≤ R → ∀ f : OrbitSurface Γ → ℝ≥0∞, Measurable f →
      (∫⁻ z in closedBall o R, f (OrbitSurface.projection Γ z)) ≤
        ENNReal.ofReal (c * Real.exp (2 * R)) * ∫⁻ p, f p ∂OrbitSurface.area Γ := by
  obtain ⟨ε,hε,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ o
  let ρ := ε / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hSep (a : Γ) (ha : a ≠ 1) : 2 * ρ ≤ dist o ((a : SL(2, ℝ)) • o) := by
    by_contra! hd
    have hεd : dist (a • o) o < ε := by
      rw [dist_comm]
      change dist o ((a : SL(2, ℝ)) • o) < ε
      rwa [show 2 * ρ = ε by dsimp [ρ]; ring] at hd
    have he := hIso.injective
      (a₁ := ⟨a • o,mem_ball.mpr hεd⟩) (a₂ := ⟨o,mem_ball_self hε⟩)
      (OrbitSurface.projection_smul Γ a o)
    exact ha (IsCancelSMul.eq_one_of_smul (congrArg Subtype.val he))
  let c := Real.exp ρ / (Real.cosh ρ - 1)
  have hc : 0 < c := div_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_cosh.mpr hρ.ne'))
  refine ⟨c,hc,fun R hR f hf => ?_⟩
  have hCard := bounded_deck_displacement_card Γ o ρ (2 * R) hρ (by positivity) hSep
  refine (lintegral_lift_closedBall_le_quotient Γ o R _
    (uniform_card_deck_smul_mem_closedBall Γ o R) f hf).trans (mul_le_mul' ?_ le_rfl)
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hCard

/-- The same quantitative folding bound for integrable real masses. -/
theorem integral_lift_closedBall_le_exponential (o : ℍ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℝ), 0 ≤ R → ∀ f : OrbitSurface Γ → ℝ,
      Continuous f → (∀ p, 0 ≤ f p) → Integrable f (OrbitSurface.area Γ) →
      (∫ z in closedBall o R, f (OrbitSurface.projection Γ z)) ≤
        c * Real.exp (2 * R) * ∫ p, f p ∂OrbitSurface.area Γ := by
  obtain ⟨c,hc,hB⟩ := lintegral_lift_closedBall_le_exponential Γ o
  refine ⟨c,hc,fun R hR f hf hPos hInt => ?_⟩
  have hLoc : IntegrableOn (fun z : ℍ => f (OrbitSurface.projection Γ z))
      (closedBall o R) (volume : Measure ℍ) :=
    (hf.comp (OrbitSurface.continuous_projection Γ)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h := hB R hR (fun p => ENNReal.ofReal (f p)) hf.measurable.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hLoc (ae_of_all _ (fun z => hPos _)),
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hPos),
    ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hPos))).mp h

end WP.V5.Task2.CriticalMoving.ActualOperator
