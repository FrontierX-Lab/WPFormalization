import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.BaseIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MovingArea WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups

/-- Actual quotient chart integration for complex raw observations. -/
theorem actual_chart_integral_complex (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {A : Set ℍ} (hA : MeasurableSet A) (hi : InjOn (OrbitSurface.projection Γ) A)
    (g : ActualPDE.Surface Γ → ℂ) (hg : Measurable g) :
    (∫ z in A,g (OrbitSurface.projection Γ z))=
      ∫ x in OrbitSurface.projection Γ '' A,g x ∂ActualPDE.surfaceArea Γ := by
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Γ hA hi
  calc
    (∫ z in A,g (OrbitSurface.projection Γ z))=
        ∫ x,g x ∂Measure.map (OrbitSurface.projection Γ) (volume.restrict A) :=
      (integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]

/-- Complex observations use the same COMPUTED actual-area Jacobian. -/
theorem actual_moving_chart_integral_complex (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (φ : ℍ → ℍ) (Φ : ℂ → ℂ) (hΦ : ∀ z : ℍ,Φ (z:ℂ)=(φ z:ℂ))
    (A : Set ℍ) (hA : MeasurableSet A) (hi : InjOn φ A)
    (hq : InjOn (OrbitSurface.projection Γ) (φ '' A))
    (hd : ∀ z∈((↑) : ℍ → ℂ) '' A,DifferentiableAt ℝ Φ z)
    (g : ActualPDE.Surface Γ → ℂ) (hg : Measurable g) :
    (∫ x in OrbitSurface.projection Γ '' (φ '' A),g x ∂ActualPDE.surfaceArea Γ)=
      ∫ z in A,hyperbolicJacobian Φ z • g (OrbitSurface.projection Γ (φ z)) := by
  have ht := (coordinate_lift_chart_data φ Φ hΦ A hA hi hd).2.2.2
  rw [←actual_chart_integral_complex Γ ht hq g hg]
  exact integral_image_hyperbolic φ Φ hΦ A hA hi hd _

/-- Domination applies to complex observations on a fixed measurable part of a
compact source chart. No continuity of the indicator is needed. -/
theorem compact_measurable_complex_integral_continuous
    {J : Set ℝ} {K A : Set ℍ} (hJ : IsCompact J) (hK : IsCompact K)
    (hA : MeasurableSet A) (hAK : A ⊆ K) {G : ℝ → ℍ → ℂ}
    (hG : ContinuousOn (Function.uncurry G) (J ×ˢ K)) :
    ContinuousOn (fun s => ∫ z in A,G s z) J := by
  obtain ⟨M,hM⟩ := (hJ.prod hK).bddAbove_image hG.norm
  apply continuousOn_of_dominated (μ := volume.restrict A) (bound := fun _ => M)
  · intro s hs
    have hc : ContinuousOn (G s) K := hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hs,hz⟩)
    exact hc.aestronglyMeasurable_of_subset_isCompact hK hA hAK
  · intro s hs
    filter_upwards [ae_restrict_mem hA] with z hz
    exact hM ⟨(s,z),⟨hs,hAK hz⟩,rfl⟩
  · exact integrableOn_const ((measure_mono hAK).trans_lt hK.measure_lt_top).ne
  · filter_upwards [ae_restrict_mem hA] with z hz
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,hAK hz⟩)

/-- The observation pullback is the FIXED original raw state on each fixed
source piece, by the genuine quotient marking. Only its actual Jacobian varies. -/
theorem marked_chart_observation_integral_continuous
    {J : Set ℝ} (hJ : IsCompact J) (Γ₀ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ₀]
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s,DiscreteTopology (Γ s)] [∀ s,IsCancelSMul (Γ s) ℍ]
    (U : Set ℍ) {K A : Set ℍ} (hK : IsCompact K) (hA : MeasurableSet A)
    (hAK : A ⊆ K) (hKU : K ⊆ U)
    (φ : ℝ → ℍ → ℍ) (Φ : ℝ × ℂ → ℂ)
    (hΦ : ∀ (s : ℝ) (z : ℍ),Φ (s,(z:ℂ))=(φ s z:ℂ))
    {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) (hΦsm : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hpos : ∀ p∈Ω,0<(Φ p).im) (hJK : ∀ s∈J,∀ z∈K,(s,(z:ℂ))∈Ω)
    (e : ∀ s : J,(OrbitSurface.projection Γ₀ '' U) ≃ₜ
      (OrbitSurface.projection (Γ s) '' (φ s.val '' U)))
    (he : ∀ (s : J) (z : U),(e s (WP.V5.Stage1.MarkedQuotientTransport.imageProjection
      (OrbitSurface.projection Γ₀) U z)).val=OrbitSurface.projection (Γ s) (φ s.val z.val))
    (hi : ∀ s : J,InjOn (φ s.val) A)
    (hq : ∀ s : J,InjOn (OrbitSurface.projection (Γ s)) (φ s.val '' A))
    (u : ActualPDE.Surface Γ₀ → ℂ) (hu : Continuous u)
    (hmeas : ∀ s : J,Measurable (transport (e s) (fun x => u x.val))) :
    Continuous (fun s : J => ∫ x in OrbitSurface.projection (Γ s) '' (φ s.val '' A),
      transport (e s) (fun x => u x.val) x ∂ActualPDE.surfaceArea (Γ s)) := by
  have hjac := (hyperbolicJacobian_continuous hΩ hΦsm hpos).comp
    (show ContinuousOn (fun p : ℝ × ℍ => (p.1,(p.2:ℂ))) (J ×ˢ K) from
      (by fun_prop : Continuous (fun p : ℝ × ℍ => (p.1,(p.2:ℂ)))).continuousOn)
    (fun p hp => hJK p.1 hp.1 p.2 hp.2)
  let G : ℝ → ℍ → ℂ := fun s z => hyperbolicJacobian (fun w => Φ (s,w)) z • u (OrbitSurface.projection Γ₀ z)
  have hG : ContinuousOn (Function.uncurry G) (J ×ˢ K) :=
    hjac.smul ((hu.comp (OrbitSurface.continuous_projection Γ₀)).comp continuous_snd).continuousOn
  have hc := compact_measurable_complex_integral_continuous hJ hK hA hAK hG
  convert continuousOn_iff_continuous_domRestrict.mp hc using 1
  funext s
  have hder : ∀ w∈((↑) : ℍ → ℂ) '' A,DifferentiableAt ℝ (fun z => Φ (s.val,z)) w := by
    rintro _ ⟨z,hz,rfl⟩
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => Φ (s.val,w)) (z:ℂ) :=
      (hΦsm.contDiffAt (hΩ.mem_nhds (hJK s.val s.property z (hAK hz)))).comp _
        (by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (s.val,w)) (z:ℂ))
    exact hh.differentiableAt (by simp)
  rw [actual_moving_chart_integral_complex (Γ s) (φ s.val) (fun w => Φ (s.val,w))
    (hΦ s.val) A hA (hi s) (hq s) hder _ (hmeas s)]
  apply setIntegral_congr_fun hA
  intro z hz
  dsimp only [G]
  rw [marked_raw_value Γ₀ (Γ s) U (φ s.val) (e s) (he s) u z (hKU (hAK hz))]

end WP.V5.Stage1.MovingObservation
